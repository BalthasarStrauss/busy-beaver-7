(* SBC7_4094.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4094) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4094_00 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LE0RD_0RG0RC_0LF---_1RD0LG_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4094_01 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LE0RD_0RG0RC_0LF---_1RD0LG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4094_02 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LG0LD_0RE1LA_1RA---_0LC0RG_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0RG0RD_0LE1RA_1LA---_0RC0LG_1LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4094_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RE1RD_---1RE_1LA0RG_0LC1LE_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4094_04 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RF0LD_1RE1LF_0RB---_0LG0RD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LF0RD_1LE1RF_0LB---_0RG0LD_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4094_05 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0RD_0LE0RD_1RF1LG_0RC0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0LD_0RE0LD_1LF1RG_0LC0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4094_06 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD1RC_0LF1LE_1LD0LD_1LG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD1LC_0RF1RE_1RD0RD_1RG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4094_07 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RB1RD_---1RE_1LA0RG_1LA1LE_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4094_08 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RB1RD_---1RE_1LA0RG_1LA1LE_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4094_09 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RB1RD_---1RE_1LA0RG_1LC1LE_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4094_10 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RE0LD_1LB0RC_1LF0RE_1RC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1LE0RD_1RB0LC_1RF0LE_1LC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_4094_11 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LD1LD_1LA1LE_0RF0LC_1RG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0RD1RD_1RA1RE_0LF0RC_1LG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4094_12 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RE1RD_---0RB_0LA1LF_0LG0LC_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0LE1LD_---0LB_0RA1RF_0RG0RC_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4094_13 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RF1LD_1LE0RF_1LA---_0RG0LC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0LF1RD_1RE0LF_1RA---_0LG0RC_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4094_14 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RG0RD_---1RE_1LA0RF_0RB1RC_0LG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
