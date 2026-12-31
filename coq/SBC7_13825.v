(* SBC7_13825.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13825) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13825_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0RB_1LA1LD_1RC0LB_1RA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13825_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13825_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0LD_0LC---_1LA0LD_1RG1RC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13825_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0LD_0LC---_1LA1RD_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13825_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0LD_0RB---_1LA0LA_1RG0LA_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13825_05 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0LD_0RB---_1LA0LA_1RG0LA_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13825_06 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0LD_0RB---_1LA0LA_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13825_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0LD_0RB0RG_1LA0LA_1RD0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13825_08 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0RD_0RB---_1LA0LG_1RC0LE_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13825_09 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0RD_0RB---_1LA0LG_1RC0LG_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13825_10 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0RD_0RB---_1LA0RG_1RC0RG_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13825_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0RD_0RB---_1LA1LG_1RC0LE_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13825_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0RD_0RC---_1LA0LB_1RG1RC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13825_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_0LE---_1LA0LB_1RG1RC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13825_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_1LB1LF_0RD0LB_1RE1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1LE1RD_1RB1RF_0LD0RB_1LE1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
