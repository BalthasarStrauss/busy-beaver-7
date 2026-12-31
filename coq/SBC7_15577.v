(* SBC7_15577.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15577) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15577_00 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1LE_0LA0LF_1RD---_0RG0RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1RE_0RA0RF_1LD---_0LG0LA_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15577_01 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1LE_0LA1RB_1RF---_0RD0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1RE_0RA1LB_1LF---_0LD0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15577_02 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1LE_0LA1RB_1RF0LF_0LD0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1RE_0RA1LB_1LF0RF_0RD0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15577_03 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1LE_0LA1RB_1RF0LG_---0RD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1RE_0RA1LB_1LF0RG_---0LD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;1] [0] [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15577_04 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1LE_0LA1RE_0RF0LG_1LA0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1RE_0RA1LE_0LF0RG_1RA0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15577_05 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1LE_0LA1RE_0RF0LG_1RA0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1RE_0RA1LE_0LF0RG_1LA0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15577_06 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1LE_0LA1RG_0RF0LD_0RC1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1RE_0RA1LG_0LF0RD_0LC1LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15577_07 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1LE_0LA1RG_0RF0LD_0RF1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1RE_0RA1LG_0LF0RD_0LF1LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15577_08 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1RE_0LA0LD_0LF0RE_1LB0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1LE_0RA0RD_0RF0LE_1RB0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15577_09 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1RE_0LA0LD_0LF0RE_1LB1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1LE_0RA0RD_0RF0LE_1RB1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15577_10 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1RE_0LA0RB_0RD1LF_1RB1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15577_11 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA0LG_0RF0LD_0RD---_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA0RG_0LF0RD_0LD---_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15577_12 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA0LG_0RF0LD_1LE0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA0RG_0LF0RD_1RE0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15577_13 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA0LG_0RF1LE_0RD0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA0RG_0LF1RE_0LD0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15577_14 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA1LE_0RF0LG_0RD1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA1RE_0LF0RG_0LD1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
