(* SBC7_16262.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16262) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16262_00 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_---0RE_1LF0RF_0LA0LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_---0LE_1RF0LF_0RA0RG_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16262_01 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_---0RE_1LF1LA_0LA0RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_---0LE_1RF1RA_0RA0LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16262_02 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_0LB0RE_0LF0RC_0RB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_0RB0LE_0RF0LC_0LB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16262_03 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LE0LD_1LB---_0RF0RA_1RF0RA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RE0RD_1RB---_0LF0LA_1LF0LA_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16262_04 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LE0LD_1LB---_0RF1LE_1RF0RA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RE0RD_1RB---_0LF1RE_1LF0LA_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16262_05 : ~halts (TM_from_str "1RB1LE_1LC0LG_0RA0LD_1LE---_1RF0LG_0LA0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0LA0RD_1RE---_1LF0RG_0RA0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16262_06 : ~halts (TM_from_str "1RB1LE_1LC0LG_0RA0LD_1LE---_1RF0LG_0LA0RG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0LA0RD_1RE---_1LF0RG_0RA0LG_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16262_07 : ~halts (TM_from_str "1RB1LE_1LC0LG_0RA1RD_---0RE_1LF0RF_0LA0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0LA1LD_---0LE_1RF0LF_0RA0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16262_08 : ~halts (TM_from_str "1RB1LE_1LC0LG_0RA1RD_---0RE_1LF0RF_0LA0LC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0LA1LD_---0LE_1RF0LF_0RA0RC_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16262_09 : ~halts (TM_from_str "1RB1LE_1LC0LG_0RB1RD_---0RE_1LF0RF_0LA0LC_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0LB1LD_---0LE_1RF0LF_0RA0RC_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16262_10 : ~halts (TM_from_str "1RB1LE_1LC0LG_0RG1RD_---0RE_1LF0LC_0LA1RB_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0LG1LD_---0LE_1RF0RC_0RA1LB_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16262_11 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RE1RD_---0LA_1LB0RF_1LB0RB_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_1LE1LD_---0RA_1RB0LF_1RB0LB_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16262_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LA1LF_1RB0LD_0LG0RE_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RA1RF_1LB0RD_0RG0LE_0LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16262_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LA1LF_1RB0LD_0LG0RE_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RA1RF_1LB0RD_0RG0LE_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16262_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LA1LF_1RB0LD_0LG0RE_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RA1RF_1LB0RD_0RG0LE_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
