(* SBC7_9489.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9489) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9489_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RF0LD_1LE1LG_0LB0LG_0LB1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LF0RD_1RE1RG_0RB0RG_0RB1LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9489_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RG0LD_1LE---_1LF0LG_0LB0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LG0RD_1RE---_1RF0RG_0RB0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9489_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RG0LD_1LE1LG_1RB0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LG0RD_1RE1RG_1LB0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_9489_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RG1LD_0LE1RB_0RE1LF_0LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LG1RD_0RE1LB_0LE1RF_0RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=01 qR=11 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9489_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RG1LD_1LA---_1RB0LF_1LA1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LG1RD_1RA---_1LB0RF_1RA1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0;1] [1;1] [1;1] [1;1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9489_05 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LF1RD_---0RE_1LF1RB_0LA0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0RF1LD_---0LE_1RF1LB_0RA0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_9489_06 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RE0LD_1LE0RA_0LF1RC_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0LE0RD_1RE0LA_0RF1LC_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_9489_07 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RE0LD_1LE0RA_0LF1RC_1LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0LE0RD_1RE0LA_0RF1LC_1RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9489_08 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RD1RD_0LF0RE_1LF0RB_0LA0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LD1LD_0RF0LE_1RF0LB_0RA0LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9489_09 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RE0LD_0RC1LF_1LD1RB_0LA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LE0RD_0LC1RF_1RD1LB_0RA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9489_10 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RF0LD_1LE---_1RB0LG_1LA0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LF0RD_1RE---_1LB0RG_1RA0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9489_11 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RF0LD_1LE---_1RB0LG_1LA0LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LF0RD_1RE---_1LB0RG_1RA0RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9489_12 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0LB0RB_0LF0LG_0RB0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0RB0LB_0RF0RG_0LB0RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9489_13 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0LB0RB_0LF0LG_0RB0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0RB0LB_0RF0RG_0LB0RC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9489_14 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0LB0RB_0LF0LG_0RB0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0RB0LB_0RF0RG_0LB0RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
