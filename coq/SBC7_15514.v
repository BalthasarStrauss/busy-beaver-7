(* SBC7_15514.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15514) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15514_00 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD1RG_0RE0LF_1LF0RF_0LA---_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD1LG_0LE0RF_1RF0LF_0RA---_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15514_01 : ~halts (TM_from_str "1RB1LC_0RC0RC_0LD1RG_0RE0LF_1LF1RB_0LA---_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_0RD1LG_0LE0RF_1RF1LB_0RA---_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15514_02 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RD_0LA1LE_0RF---_0LD0RG_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LD_0RA1RE_0LF---_0RD0LG_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15514_03 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RD_0LA1RE_1LE0LF_0RA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LD_0RA1LE_1RE0RF_0LA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15514_04 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RD_0RE0RG_0LF1LF_0LA---_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LD_0LE0LG_0RF1RF_0RA---_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15514_05 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RE_0LA0LF_1LA1RF_0RC1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LE_0RA0RF_1RA1LF_0LC1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15514_06 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RE_0LA0LG_0LA1RF_0LC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LE_0RA0RG_0RA1LF_0RC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15514_07 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RE_0LA0LG_0LA1RF_0RC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LE_0RA0RG_0RA1LF_0LC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15514_08 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RE_0LA0LG_1LA1RF_0LC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LE_0RA0RG_1RA1LF_0RC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15514_09 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RE_0LA0LG_1LA1RF_0RC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LE_0RA0RG_1RA1LF_0LC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15514_10 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RE_0LA0RF_1LA1LB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LE_0RA0LF_1RA1RB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15514_11 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RE_0LA0RF_1LA1LB_0LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LE_0RA0LF_1RA1RB_0RG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15514_12 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RE_0LA1RF_1LA1LB_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LE_0RA1LF_1RA1RB_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15514_13 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RF_0RD1LE_0LA1LG_1LA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LF_0LD1RE_0RA1RG_1RA0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15514_14 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0RF_0RE0LF_1LA1LF_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0LF_0LE0RF_1RA1RF_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
