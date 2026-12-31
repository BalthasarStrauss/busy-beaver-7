(* SBC7_11858.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11858) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11858_00 : ~halts (TM_from_str "1RB1RF_0LB0LC_1RD1LE_1RA---_0LC1LE_0RA0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11858_01 : ~halts (TM_from_str "1RB1RF_0LB0RC_0RD1RG_1LE0RA_1LF0LC_1RD0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11858_02 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD0RE_1LA0RF_1LA0RD_---0LG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB0LC_1RD0LE_1RA0LF_1RA0LD_---0RG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11858_03 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD0RE_1LA0RF_1LA0RE_---0LG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB0LC_1RD0LE_1RA0LF_1RA0LE_---0RG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11858_04 : ~halts (TM_from_str "1RB1RF_0LB0RC_1LD1RE_1LA0RF_0RC1LB_---0LG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB0LC_1RD1LE_1RA0LF_0LC1RB_---0RG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11858_05 : ~halts (TM_from_str "1RB1RF_0LB0RC_1RD1RC_1LE1RA_---1LA_1LE0LG_1LC1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11858_06 : ~halts (TM_from_str "1RB1RF_0LB1LC_0LD0RB_1RE1LA_0RA---_0RG0LC_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11858_07 : ~halts (TM_from_str "1RB1RF_0LB1LC_0LD0RF_1RE1LC_0RA---_0RG0LB_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11858_08 : ~halts (TM_from_str "1RB1RF_0LB1LC_0LD0RF_1RE1LC_0RA---_0RG0RB_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11858_09 : ~halts (TM_from_str "1RB1RF_0LB1LC_0LD0RF_1RE1RB_0RA---_0RG0LB_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11858_10 : ~halts (TM_from_str "1RB1RF_0LB1LC_0LD0RF_1RE1RB_0RA---_0RG0RB_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11858_11 : ~halts (TM_from_str "1RB1RF_0LB1LC_0RD1LG_0LA1RE_0RF0LC_1RC---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB1RC_0LD1RG_0RA1LE_0LF0RC_1LC---_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11858_12 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LB_0RD1LE_1RA0RB_0RG0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11858_13 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LE_0RD1LE_1RA0RB_0RG0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11858_14 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LG_0RD1LE_1RA0RB_0RE0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
