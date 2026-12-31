(* SBC7_16284.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16284) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_00 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LA1RD_---0RE_0LF1RB_0RG0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RA1LD_---0LE_0RF1LB_0LG0RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_01 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LA1RD_---0RE_0LF1RB_1RG0LC_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RA1LD_---0LE_0RF1LB_1LG0RC_0RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16284_02 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LA1RD_---0RE_0LF1RB_1RG0LC_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RA1LD_---0LE_0RF1LB_1LG0RC_1RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_03 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LA1RD_---0RE_1LF0LG_0LA1RF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RA1LD_---0LE_1RF0RG_0RA1LF_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_04 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LA1RD_---0RE_1LF1RB_0LA0RG_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RA1LD_---0LE_1RF1LB_0RA0LG_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_05 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LA1RD_0LG0RE_0LF1RB_0RD0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RA1LD_0RG0LE_0RF1LB_0LD0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_06 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LA1RD_0RG0RE_0LF1LF_0RB0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RA1LD_0LG0LE_0RF1RF_0LB0RC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_07 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LA1RD_1LC0RE_0LF1RB_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RA1LD_1RC0LE_0RF1LB_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_08 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LA1RD_1LG0RE_0LF1RB_0RD0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RA1LD_1RG0LE_0RF1LB_0LD0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16284_09 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LD0LB_0LE0RD_1RA0LF_0LB1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RD0RB_0RE0LD_1LA0RF_0RB1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_10 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LF1RD_---0RE_1LF0LG_0LA0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RF1LD_---0LE_1RF0RG_0RA0LG_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_11 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LF1RD_0RA0RE_1LF0LD_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0RF1LD_0LA0LE_1RF0RD_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_12 : ~halts (TM_from_str "1RB1LE_1LC1LD_0RA1RD_---0RE_1LF0LC_0LA0RG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0LA1LD_---0LE_1RF0RC_0RA0LG_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_13 : ~halts (TM_from_str "1RB1LE_1LC1LD_0RA1RD_---0RE_1LF0LC_0LA1RG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0LA1LD_---0LE_1RF0RC_0RA1LG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16284_14 : ~halts (TM_from_str "1RB1LE_1LC1LD_0RA1RD_---0RE_1LF0LC_0LA1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_0LA1LD_---0LE_1RF0RC_0RA1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
