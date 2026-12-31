(* SBC7_20345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20345_00 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_0LC1LE_1LF0LD_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20345_01 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_0LD1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20345_02 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_0LF1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20345_03 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_0RB1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20345_04 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_1LB1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20345_05 : ~halts (TM_from_str "1RB1RG_0LC---_0LE1LD_1LE0LB_1RF0RC_1LD1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20345_06 : ~halts (TM_from_str "1RB1RG_0LC---_0LE1LD_1LE0LB_1RF0RC_1RB1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20345_07 : ~halts (TM_from_str "1RB1RG_0LC---_0LE1RD_1RC1LE_1LF0LD_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20345_08 : ~halts (TM_from_str "1RB1RG_0LC---_0LF0LD_0LE1LD_1RF1RG_1RA0RE_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20345_09 : ~halts (TM_from_str "1RB1RG_0LC---_0LF1LD_0RE0LB_1LF1LE_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20345_10 : ~halts (TM_from_str "1RB1RG_0LC---_0LF1LD_1RE1LB_1LF0RD_0RA0LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RF1RD_1LE1RB_1RF0LD_0LA0RG_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20345_11 : ~halts (TM_from_str "1RB1RG_0LC---_0LF1LD_1RE1LB_1LF0RD_0RA0LG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RF1RD_1LE1RB_1RF0LD_0LA0RG_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20345_12 : ~halts (TM_from_str "1RB1RG_0LC---_0LG1LD_1LE0LE_0LF0RA_1RC0LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RG1RD_1RE0RE_0RF0LA_1LC0RA_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20345_13 : ~halts (TM_from_str "1RB1RG_0LC---_0RD1RD_0LD1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20345_14 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0RB_1LE0LE_0LF0RA_1RD0LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RD0LB_1RE0RE_0RF0LA_1LD0RA_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
