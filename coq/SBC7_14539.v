(* SBC7_14539.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14539) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_00 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RF0RD_0LE---_1LB1RC_0RE1LA_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_01 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RF0RD_0LE---_1LB1RC_0RE1LA_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_02 : ~halts (TM_from_str "1RB0RB_0LC1LC_0RF0LD_0LE---_1RC1LB_1LD1RG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RC_0LF0RD_0RE---_1LC1RB_1RD1LG_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_03 : ~halts (TM_from_str "1RB0RB_0LC1LC_0RG0LD_0LE---_1RF1LB_0RB1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RC_0LG0RD_0RE---_1LF1RB_0LB1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_04 : ~halts (TM_from_str "1RB0RB_0LC1LC_0RG0LD_0LE---_1RF1LB_0RG1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RC_0LG0RD_0RE---_1LF1RB_0LG1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14539_05 : ~halts (TM_from_str "1RB0RB_0LC1LC_0RG0LD_0LE0RF_1RA1LB_1LE---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RC_0LG0RD_0RE0LF_1LA1RB_1RE---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D B [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_06 : ~halts (TM_from_str "1RB0RB_0LC1LD_1RD1LA_0RF0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RD_1LD1RA_0LF0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_07 : ~halts (TM_from_str "1RB0RB_0LC1LD_1RD1LA_0RF0LE_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RD_1LD1RA_0LF0RE_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_08 : ~halts (TM_from_str "1RB0RB_0LC1LD_1RE1LA_0LG0LE_0RF0LB_1LB0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RD_1LE1RA_0RG0RE_0LF0RB_1RB0LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_09 : ~halts (TM_from_str "1RB0RB_0LC1LD_1RE1LA_0RA0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RD_1LE1RA_0LA0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_10 : ~halts (TM_from_str "1RB0RB_0LC1LD_1RE1LA_0RF0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RD_1LE1RA_0LF0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14539_11 : ~halts (TM_from_str "1RB0RB_0LC1LD_1RE1LA_0RF0LE_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RD_1LE1RA_0LF0RE_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_12 : ~halts (TM_from_str "1RB0RB_0LC1LD_1RF0LD_0LE---_1RC1LB_1LA1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RD_1LF0RD_0RE---_1LC1RB_1RA1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_13 : ~halts (TM_from_str "1RB0RB_0LC1LE_0LG1RD_1LA0LC_0LF1RE_1LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RE_0RG1LD_1RA0RC_0RF1LE_1RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14539_14 : ~halts (TM_from_str "1RB0RB_0LC1LE_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RE_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
