(* SBC7_4524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_4524_00 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RD_1LB0RG_1LB0LF_1RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_4524_01 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RE_0LC0RG_1LB0LF_1RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_4524_02 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RE_1LB0RG_1LB0LF_1RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_4524_03 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RG_1LB0RG_0RF1LF_0LD1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_4524_04 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RG_1LB0RG_0RF1LF_0LD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_4524_05 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RG_1LE0RG_0RA1LF_0LD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4524_06 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD---_1LB0RE_1RD1LC_1LA1RB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD---_1RB0LE_1LD1RC_1RA1LB_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4524_07 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD0RB_0LA1RE_1LC1RA_0RG---_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4524_08 : ~halts (TM_from_str "1RB0LG_1RC0LF_0RD0RB_1LE0RG_1RF0LA_---1LE_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4524_09 : ~halts (TM_from_str "1RB0LG_1RC0LF_0RD1LA_1LE1RG_0LB---_0RD1LE_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_4524_10 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RB_1RC1LE_0LC1LF_1RA1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD0LB_1LC1RE_0RC1RF_1LA1RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4524_11 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1LE_0LE0LC_0LA1RB_---0RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD1RE_0RE0RC_0RA1LB_---0LA_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4524_12 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD0RB_1LE0RG_0LA0RF_---1LE_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4524_13 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD1LC_1RE1RE_1LF0RB_0RD0LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=0101 *)
Lemma sbc7_4524_14 : ~halts (TM_from_str "1RB0LG_1RC0LG_0RD0LC_1LE0LC_0LF0LA_1RA1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RG_0LD0RC_1RE0RC_0RF0RA_1LA1RD_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1;0;1] [1;1;0;1] 15000%N. Qed.
