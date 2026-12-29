(* SBC7_3649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3649_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_1LA0RE_0LG0LF_1LA1LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3649_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_1LA1LF_0LF0LD_1LC1RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=010011 d1a=01 *)
Lemma sbc7_3649_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_0RE0RB_1LD0LF_1LA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_3649_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_1LA1RF_1LG0LD_1RG---_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_3649_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RF_0RE0RB_1LD0LF_1LA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3649_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RF_1LA1LF_1RC0LD_0RA1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_3649_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_0RE1LF_1LC0LD_0RF1LA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_3649_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_0RE1LF_1LC0LD_1RB1LA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3649_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA0RA_1RC0LF_1LA1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3649_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1LF_1RC0LD_0RA1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_3649_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1RF_1LG0LD_1RG---_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_3649_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1LA_1LA0LG_0LD1LF_0RB0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1RA_1RA0RG_0RD1RF_0LB0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3649_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LE1RB_1LA0LF_0RE1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RE1LB_1RA0RF_0LE1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=- *)
Lemma sbc7_3649_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RG_0LA---_1LA1LF_0RB0LA_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LG_0RA---_1RA1RF_0LB0RA_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=- *)
Lemma sbc7_3649_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RG_0LA---_1LA1LF_1RB0LA_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LG_0RA---_1RA1RF_1LB0RA_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.
