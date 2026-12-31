(* SBC7_13503.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13503) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13503_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB1RF_1RF---_0RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13503_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB1RF_1RF---_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13503_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB1RF_1RF0LG_0RA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13503_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB1RF_1RF0RG_0RA0RE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13503_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_0LB1RG_1RF1LC_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13503_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_1LC0LB_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13503_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RB_1LC0LB_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13503_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_0RB0RF_0RA0RB_1LG1LF_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13503_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_0RB1LF_0RA0RB_1LG0LB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13503_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1LB1LF_0RA0RB_1LG0LB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13503_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0LF1LD_0LG0RA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1LB0RF_0RF1RD_0RG0LA_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13503_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0LF1LD_0LG0RA_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1LB0RF_0RF1RD_0RG0LA_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13503_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0LF1LD_0LG0RA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1LB0RF_0RF1RD_0RG0LA_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13503_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0LF1LD_0LG0RD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1LB0RF_0RF1RD_0RG0LD_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13503_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0LF1LD_0LG0RD_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1LB0RF_0RF1RD_0RG0LD_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
