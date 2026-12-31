(* SBC7_16144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RB_0LA1RB_0RD0RE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RB_0LA1RB_0RD1LE_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RB_0LA1RB_0RD1RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RB_0LA1RB_0RD1RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RB_0LF0RB_0RD1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RB_0LF0RB_0RD1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16144_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RB_0LF1RB_0RD1RD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RB_0RF0RB_0RD1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RB_0RF1LB_0RD1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RB_0RF1LF_0RD1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RC_0LB0LF_0RC1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LF_0RA0LC_0RB0RF_0LC1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RC_0LB0RC_0RC1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LF_0RA0LC_0RB0LC_0LC1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16144_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RC_0LB1LB_0RE1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LF_0RA0LC_0RB1RB_0LE1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RC_0LB1RF_0RC1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LF_0RA0LC_0RB1LF_0LC1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16144_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0LA0RD_0LB0LF_0RC1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LF_0RA0LD_0RB0RF_0LC1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
