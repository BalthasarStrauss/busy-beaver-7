(* SBC7_10436.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10436) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10436_00 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD1RD_1RE0RB_1LF0LA_---1RE_0LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10436_01 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD1RD_1RE0RB_1RF0LA_0LE---_0LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10436_02 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD1RD_1RE0RB_1RF0LA_1LE---_0LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10436_03 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD---_1LE1LD_1RB0LF_1RG0RA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LF_0RD---_1RE1RD_1LB0RF_1LG0LA_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_10436_04 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD0RB_0RA1LE_1LF1RB_1LC0LA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10436_05 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD0RE_1LC0RC_1LA0LE_0RB0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10436_06 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD1LA_0RB0LE_1LA0RD_1RE---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10436_07 : ~halts (TM_from_str "1RB1LG_1RC0RF_0RD0LA_1LE---_1LB0RA_0RE0LA_1RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10436_08 : ~halts (TM_from_str "1RB1LG_1RC0RF_0RD0RA_0LE1RG_1LB0LC_0RC1LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10436_09 : ~halts (TM_from_str "1RB1LG_1RC0RF_0RD0RB_0RE0LE_1LA1RC_1RE---_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10436_10 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LC1LD_0LA0LE_0LB0RA_1LE1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LF_1RC1RD_0RA0RE_0RB0LA_1RE1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=110110 d1a=11 *)
Lemma sbc7_10436_11 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LE_0RC1LD_1LF1LB_1LA0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0RE_0LC1RD_1RF1RB_1RA0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10436_12 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_0LA0LE_1RA1LD_0LA---_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10436_13 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10436_14 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
