(* SBC7_19867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19867_00 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LA_1LB0RC_1LF1LG_0LD0LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RA_1RB0LC_1RF1RG_0RD0RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19867_01 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LA_1LB0RC_1LF1RG_0LD0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RA_1RB0LC_1RF1LG_0RD0RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19867_02 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LB_1LB0LE_0LB1RA_---1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RB_1RB0RE_0RB1LA_---1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19867_03 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LB_1LB1RB_0LB0RA_1LG---_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RB_1RB1LB_0RB0LA_1RG---_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19867_04 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LB_1LB1RB_0LB1RA_---1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RB_1RB1LB_0RB1LA_---1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19867_05 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD1RA_0RE0LA_1LF0RB_0LA1RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19867_06 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD1RA_0RE0LA_1LF0RB_0LA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19867_07 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD1RA_0RE0LE_1LF0RB_0LA0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19867_08 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD1RA_0RE0RB_1LF0LA_0LA1RE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19867_09 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD1RA_0RE0RB_1LF0LE_0LA0RE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19867_10 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD1RA_1RE0LA_1LD0RB_0LA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19867_11 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD1RA_1RE0RB_1LE0LA_0LA1RE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19867_12 : ~halts (TM_from_str "1RB1LF_0RC1LG_0RD0RG_1LD1LE_0LF---_0LA0LD_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_0LD0LG_1RD1RE_0RF---_0RA0RD_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19867_13 : ~halts (TM_from_str "1RB1LF_0RC1LG_0RD0RG_1LD1LE_0LF---_0LA0LD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_0LD0LG_1RD1RE_0RF---_0RA0RD_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19867_14 : ~halts (TM_from_str "1RB1LF_0RC1LG_0RD0RG_1LD1LE_0LF---_0LA0LD_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_0LD0LG_1RD1RE_0RF---_0RA0RD_1LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
