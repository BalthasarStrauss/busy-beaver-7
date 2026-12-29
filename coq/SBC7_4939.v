(* SBC7_4939.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4939) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4939_00 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RE0LD_1LC1LD_---1RF_1RG1RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4939_01 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RE0LD_1LC1LD_0RG1RF_1RC1RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4939_02 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RE0LD_1LC1LD_0RG1RF_1RC1RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4939_03 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RE1LD_1LB1RE_0RD1LA_0LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LF_1LE1RD_1RB1LE_0LD1RA_0RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4939_04 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RF0LD_0RE0LG_1LB1RC_0RE1LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4939_05 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RF0LD_0RE1LG_1LB1RC_0RE1LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4939_06 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RF0LD_0RE1LG_1LB1RC_0RE1LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4939_07 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RF0LD_0RE1RB_1LB1RG_0RE---_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4939_08 : ~halts (TM_from_str "1RB0RB_0LC0RG_---0LD_1LE1LD_1RF0LD_0RA1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4939_09 : ~halts (TM_from_str "1RB0RB_0LC0RG_---0LD_1LE1LD_1RF0LD_1LC1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4939_10 : ~halts (TM_from_str "1RB0RB_0LC0RG_---0LD_1LE1LD_1RF0LD_1LE1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4939_11 : ~halts (TM_from_str "1RB0RB_0LC0RG_---0LD_1RE0LF_1LD1RG_1LD1LF_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4939_12 : ~halts (TM_from_str "1RB0RB_0LC0RG_---1RD_1LE1LD_1RF0LD_0LC1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4939_13 : ~halts (TM_from_str "1RB0RB_0LC0RG_---1RD_1LE1LD_1RF0LD_0LE1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4939_14 : ~halts (TM_from_str "1RB0RB_0LC0RG_---1RD_1LE1LD_1RF0LD_1LE1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
