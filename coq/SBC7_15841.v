(* SBC7_15841.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15841) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_00 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_01 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LF_1LC0RC_0RB1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RF_1RC0LC_0LB1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_02 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0RF_1LC0RC_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0LF_1RC0LC_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_03 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0RF_1LC0RC_0RB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0LF_1RC0LC_0LB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_04 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0RF_1LC0RC_0RF1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0LF_1RC0LC_0LF1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_05 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LB_1LC0RC_0RA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RB_1RC0LC_0LA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_06 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LB_1LC0RC_0RA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RB_1RC0LC_0LA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_07 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LB_1LC0RC_0RG---_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RB_1RC0LC_0LG---_0LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_08 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LB_1LC0RC_1RA0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RB_1RC0LC_1LA0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_09 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LF_1LC0RC_0LA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RF_1RC0LC_0RA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_10 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LF_1LC0RC_0LG0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RF_1RC0LC_0RG0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_11 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LF_1LC0RC_0RB1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RF_1RC0LC_0LB1LG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_12 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LF_1LC0RC_1LG0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RF_1RC0LC_1RG0LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15841_13 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LG_1LF0RC_0LA0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RG_1RF0LC_0RA0RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15841_14 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1RF_1LC0RC_0RB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1LF_1RC0LC_0LB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
