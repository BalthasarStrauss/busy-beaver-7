(* SBC7_14337.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14337) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RC_0LE0RG_0RA1LF_1RF1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LC_0RE0LG_0LA1RF_1LF1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14337_01 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RC_1LE0RF_1RB1LF_0LE0LA_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LC_1RE0LF_1LB1RF_0RE0RA_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14337_02 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RC_1RE0LC_0LD1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_14337_03 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE0RF_0LA1LE_0LF1RB_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_1LE0LF_0RA1RE_0RF1LB_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_04 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE---_0RF1LF_0LA0RG_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_05 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE---_0RF1RF_0LA0RB_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_06 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE0LA_0RF1RF_0LA0RB_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE0LE_0RF1RF_0LA0RB_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_08 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE0RA_0RF1LD_0LA0RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_09 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE0RG_0RF1RF_0LA0RB_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_10 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE0RG_0RF1RF_0LA0RB_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_11 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_0RF1LD_0LA0RB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_12 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_0RF1LD_0LA0RB_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_0RF1LD_0LA0RB_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14337_14 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_0RF1LD_0LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
