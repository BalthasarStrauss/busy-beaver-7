(* SBC7_15418.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15418) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_00 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LD1LF_0LA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RD1RF_0RA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_01 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LF---_0LA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RF---_0RA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_02 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LF0LA_0LA---_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RF0RA_0RA---_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_03 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LF0LD_0LA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RF0RD_0RA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_04 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LF0RF_0LA---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RF0LF_0RA---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_05 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LF0RG_0LA---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RF0LG_0RA---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_06 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LF1LB_0LA---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RF1RB_0RA---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_07 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LF1LB_0LA---_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RF1RB_0RA---_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15418_08 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LF1LF_0LA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RF1RF_0RA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_09 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LF1LG_0LA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RF1RG_0RA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_10 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LF_1LF1RD_0LA1LB_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RF_1RF1LD_0RA1RB_1LD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_11 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LG_1LD1LF_0LA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RG_1RD1RF_0RA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_12 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LG_1LF---_0LA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RG_1RF---_0RA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_13 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LG_1LF---_0RF1LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RG_1RF---_0LF1RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15418_14 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RG_0RE0LG_1LF0LA_1RF1LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LG_0LE0RG_1RF0RA_1LF1RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
