(* SBC7_13109.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13109) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13109_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF0LD_1LC1RG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF0RD_1RC1LG_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13109_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF0LD_1LE1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF0RD_1RE1RG_1RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13109_02 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF0LD_1LE1RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF0RD_1RE1LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13109_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF1RD_1LC1RG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF1LD_1RC1LG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13109_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA1LE_0RF---_1LG0RG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA1RE_0LF---_1RG0LG_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13109_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LE---_1RF0LB_1LC1RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RE---_1LF0RB_1RC1LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13109_06 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_1LC1LG_1LD1RE_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1RC1RG_1RD1LE_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13109_07 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_1LC1LG_1RE0LC_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1RC1RG_1LE0RC_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13109_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_1LC1LG_1RE1RE_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1RC1RG_1LE1LE_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13109_09 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_1LC1RG_1LD1RE_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1RC1LG_1RD1LE_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13109_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_0RF1LF_0LB1LA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_0LF1RF_0RB1RA_1RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13109_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_0RF1LG_1LC1LA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_0LF1RG_1RC1RA_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13109_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RF0LD_1LA---_0RF1LC_1LG1LA_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LF0RD_1RA---_0LF1RC_1RG1RA_1LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13109_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_0RF1LG_1LC1LA_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_0LF1RG_1RC1RA_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13109_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_1RF1LG_1LC0RE_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_1LF1RG_1RC0LE_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
