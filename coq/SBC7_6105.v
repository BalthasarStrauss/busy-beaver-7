(* SBC7_6105.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6105) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6105_00 : ~halts (TM_from_str "1RB0RF_0LC---_1RE1LD_0LE1LE_0RF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LE1RD_0RE1RE_0LF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6105_01 : ~halts (TM_from_str "1RB0RF_0LC---_1RE1LD_0LE1LG_0RF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LE1RD_0RE1RG_0LF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6105_02 : ~halts (TM_from_str "1RB0RF_0LC---_1RF0LD_0RE1LB_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6105_03 : ~halts (TM_from_str "1RB0RF_0LC---_1RF0LD_0RE1RB_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6105_04 : ~halts (TM_from_str "1RB0RF_0LC---_1RF0LD_1LE0RC_1LC0LB_1LC1RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LF0RD_1RE0LC_1RC0RB_1RC1LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6105_05 : ~halts (TM_from_str "1RB0RF_0LC---_1RF0RD_0LE0RA_0RB0LF_0RG1LD_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6105_06 : ~halts (TM_from_str "1RB0RF_0LC---_1RF0RD_0LE0RA_1RF0LF_0RG1LD_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6105_07 : ~halts (TM_from_str "1RB0RF_0LC---_1RF1LD_0LE0LG_0RF0RA_1RD1RE_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6105_08 : ~halts (TM_from_str "1RB0RF_0LC---_1RF1LD_0LE0RA_1LC0LB_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LF1RD_0RE0LA_1RC0RB_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6105_09 : ~halts (TM_from_str "1RB0RF_0LC---_1RF1LD_1LE0LC_0LC1RC_1RE1RG_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6105_10 : ~halts (TM_from_str "1RB0RF_0LC---_1RF1RD_0LE0RA_1RF0LF_0RG1LD_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6105_11 : ~halts (TM_from_str "1RB0RF_0LC---_1RG0LD_0RE1LB_1LF1RC_0LC0RG_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6105_12 : ~halts (TM_from_str "1RB0RF_0LC---_1RG0LD_0RE1LB_1LF1RC_0RD0RG_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6105_13 : ~halts (TM_from_str "1RB0RF_0LC---_1RG0LD_0RE1LF_1LF1RC_0LC0RG_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6105_14 : ~halts (TM_from_str "1RB0RF_0LC---_1RG0LD_0RE1RB_1LF1RC_0LC0RG_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
