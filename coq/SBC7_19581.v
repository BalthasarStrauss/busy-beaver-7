(* SBC7_19581.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19581) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19581_00 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_1LE0LG_1LF0RB_0RE---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_0LE---_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19581_01 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_1LE0LG_1LF0RB_0RE---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_0LE---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19581_02 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD---_0LE1LG_0LF1RF_1LA0RG_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD---_0RE1RG_0RF1LF_1RA0LG_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19581_03 : ~halts (TM_from_str "1RB1LD_0RC1RC_0RD1RF_0LE1RC_1LA0LB_0RE0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D E [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19581_04 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LC0LA_0LF1RE_0RB0LB_0LG0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LC_1RC0RA_0RF1LE_0LB0RB_0RG0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19581_05 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LC0LA_0LF1RE_0RB1LC_0LG0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LC_1RC0RA_0RF1LE_0LB1RC_0RG0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19581_06 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD0RD_0LE0RE_0RA0LF_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LC_1RD0LD_0RE0LE_0LA0RF_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19581_07 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD1RE_0LA0LE_0RF0LA_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19581_08 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD1RE_0LA0LE_0RF0LG_1LA0RB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19581_09 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD1RE_0LA0LG_0RF0LA_1LA0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19581_10 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LA0RE_1RC0LD_0LE1RF_0RA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19581_11 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LA0RE_1RC0LD_1RB1RF_0RA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19581_12 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LD1RA_0LA0RE_0RB0LF_1LG---_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19581_13 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LD1RE_0LA0LE_1RF0LB_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19581_14 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LD1RE_0LA0LG_0RF0LB_1RC0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
