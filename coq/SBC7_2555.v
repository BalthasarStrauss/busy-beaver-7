(* SBC7_2555.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2555) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2555_00 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RB0RD_1LE0RG_0LF0RB_1LA---_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2555_01 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1RC_1LE0RA_1LF1LD_1RC0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2555_02 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1RC_1LE0RA_1LF1LD_1RC1RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2555_03 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RE1LD_1LB0RC_0RF0LA_0RA1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2555_04 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RE1RD_0RB1LF_1LF---_0LA0RD_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2555_05 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RF0RD_1LE0RG_0LF0RB_1LA---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2555_06 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RG0RD_0LE---_1LF1RB_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1LG0LD_0RE---_1RF1LB_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2555_07 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RG0RD_1LE---_0LF0RF_0LC0RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2555_08 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RG0RD_1LE---_0LF0RF_0LC0RG_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2555_09 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RG0RD_1LE1RC_0LF0RB_1LA---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2555_10 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RG1RD_0LE---_1RB1LF_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1LG1LD_0RE---_1LB1RF_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2555_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0LB_1LF1RG_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2555_12 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0LB_1LF1RG_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_2555_13 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0LB_1LF1RG_0LA0RB_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2555_14 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0LC_1LF1RG_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.
