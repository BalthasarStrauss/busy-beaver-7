(* SBC7_13895.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13895) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_00 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0RA0LA_1RC1LD_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_01 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0RA0LA_1RC1LD_0RG0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_02 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0RE---_0RC1LF_0LA1RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=- *)
Lemma sbc7_13895_03 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_1LA---_1LC1LF_0LA0RG_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LA_1RA---_1RC1RF_0RA0LG_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_04 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_1RD1LA_1RB0LB_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_05 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RB_0LA0LB_1RC1LG_0LA0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LB_0RA0RB_1LC1RG_0RA0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_06 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RE_0LE1RA_1RB0RF_0LC0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_07 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RE_1RD1LA_1RB0LB_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_08 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RF_0LA---_0RC1RD_0RG1RB_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_09 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RF_0LA---_0RC1RD_0RG1RE_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13895_10 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RF_0LA---_0RC1RG_1RG0LD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13895_11 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RF_0LA---_0RC1RG_1RG0LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_12 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RF_0LA0RE_0RC0RG_0RD0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_13 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RF_0LA0RE_0RC0RG_0RD1RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13895_14 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_0LA0RB_1RC0LF_0RC---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
