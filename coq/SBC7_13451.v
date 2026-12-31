(* SBC7_13451.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13451) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13451_00 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD---_1LA1LG_0RA0RF_1RE0LF_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B E [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13451_01 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD---_1LA1LG_1RF0RE_0RA0RB_1LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B F [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13451_02 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD0RA_1LA0LG_1RA1RF_1LE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_1RD0LA_1RA0RG_1LA1LF_1RE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13451_03 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD0LD_1RB0LF_1RC0RE_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13451_04 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD0LD_1RB0LG_0RG0RF_1RC---_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13451_05 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD0LD_1RB1LE_0RC0RF_1RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13451_06 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD0LG_1RB1LE_---0RF_1RC0RD_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13451_07 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD0LG_1RB1LE_---0RF_1RC0RD_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13451_08 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD1LC_0RE0RB_1LA1RF_0RG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13451_09 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD1LF_1RB0LE_0LC0RC_0LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_1LD1RF_1LB0RE_0RC0LC_0RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13451_10 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD1LF_1RB0LE_0LC0RC_0LD0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_1LD1RF_1LB0RE_0RC0LC_0RD0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13451_11 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD1LF_1RB0LE_0LC0RC_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_1LD1RF_1LB0RE_0RC0LC_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13451_12 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD1LF_1RB0LE_0LC0RC_0LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_1LD1RF_1LB0RE_0RC0LC_0RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13451_13 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD1LF_1RB0LG_---0RC_0LD1LB_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_1LD1RF_1LB0RG_---0LC_0RD1RB_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13451_14 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD1LF_1RB1RG_0LC0RC_0LD1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_1LD1RF_1LB1LG_0RC0LC_0RD1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
