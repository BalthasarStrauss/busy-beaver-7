(* SBC7_14325.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14325) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14325_00 : ~halts (TM_from_str "1RB0LG_0LC1LD_0LA0RD_1RE0LC_1LF1RB_---0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_0RA0LD_1LE0RC_1RF1LB_---0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14325_01 : ~halts (TM_from_str "1RB0LG_0LC1LD_0LA0RD_1RE0LC_1LF1RB_0RA1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_0RA0LD_1LE0RC_1RF1LB_0LA1RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14325_02 : ~halts (TM_from_str "1RB0LG_0LC1LD_0LA0RD_1RE0LC_1LF1RB_1LD0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_0RA0LD_1LE0RC_1RF1LB_1RD0RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14325_03 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LA1RD_0LE1LF_0LA0RF_1RC0RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1RA1LD_0RE1RF_0RA0LF_1LC0LB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14325_04 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LD0RC_0LE0RD_1RA1LF_0LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1RD0LC_0RE0LD_1LA1RF_0RA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14325_05 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LD0RC_0LE0RD_1RA1LF_0LA1LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1RD0LC_0RE0LD_1LA1RF_0RA1RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14325_06 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LD0RC_0LE0RD_1RA1LF_0LA1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1RD0LC_0RE0LD_1LA1RF_0RA1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14325_07 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LD0RC_0LE0RD_1RA1LF_0LA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1RD0LC_0RE0LD_1LA1RF_0RA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14325_08 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LD0RC_0LE0RD_1RA1LF_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1RD0LC_0RE0LD_1LA1RF_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14325_09 : ~halts (TM_from_str "1RB0LG_0LC1LD_1RD1LA_0RF0LE_0RF0LB_1LB0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1LD1RA_0LF0RE_0LF0RB_1RB0LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14325_10 : ~halts (TM_from_str "1RB0LG_0LC1LD_1RD1LA_0RF0LE_0RF0LB_1LB0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1LD1RA_0LF0RE_0LF0RB_1RB0LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14325_11 : ~halts (TM_from_str "1RB0LG_0LC1LD_1RD1LA_0RF1LE_1LF0RA_1LB0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1LD1RA_0LF1RE_1RF0LA_1RB0LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14325_12 : ~halts (TM_from_str "1RB0LG_0LC1LD_1RE1LA_0RF0LE_0RF0LB_1LB0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1LE1RA_0LF0RE_0LF0RB_1RB0LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14325_13 : ~halts (TM_from_str "1RB0LG_0LC1LD_1RE1LA_0RF0LE_0RF0LB_1LB0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1LE1RA_0LF0RE_0LF0RB_1RB0LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14325_14 : ~halts (TM_from_str "1RB0LG_0LC1LD_1RE1LA_0RF0LE_0RF0LB_1LB0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_1LE1RA_0LF0RE_0LF0RB_1RB0LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
