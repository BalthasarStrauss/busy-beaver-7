(* SBC7_13502.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13502) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13502_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LE_1RA0LF_0LD1LG_0LC0RD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1RE_1LA0RF_0RD1RG_0RC0LD_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13502_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LE_1RA0LF_0LD1LG_0LC0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1RE_1LA0RF_0RD1RG_0RC0LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13502_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LE_1RA0LF_0LD1LG_0LC0RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1RE_1LA0RF_0RD1RG_0RC0LF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13502_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LE_1RA0LF_0LD1LG_1LA0RD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1RE_1LA0RF_0RD1RG_1RA0LD_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13502_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LE_1RA0LF_0LD1LG_1LA0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1RE_1LA0RF_0RD1RG_1RA0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13502_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LE_1RA0LF_0LD1LG_1LA0RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1RE_1LA0RF_0RD1RG_1RA0LD_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13502_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB---_1LB1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13502_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB---_1RB1RF_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13502_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB---_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13502_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB---_1RF1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13502_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB---_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13502_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB0LF_1RF---_0RA0RG_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13502_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB0RE_1RF1RG_0RA0RE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13502_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB0RG_1RF1LC_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13502_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB1RF_1RF---_0RA0RG_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
