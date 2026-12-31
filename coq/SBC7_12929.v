(* SBC7_12929.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12929) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12929_00 : ~halts (TM_from_str "1RB0LB_0LC0LG_1RF1LD_1LE0RE_0LC1LA_0RD0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_1LF1RD_1RE0LE_0RC1RA_0LD0RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12929_01 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_0RF---_1LG0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_0LF---_1RG0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12929_02 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_0RF1LG_1LC0RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_0LF1RG_1RC0LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12929_03 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_1RF0RF_1LE1LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_1LF0LF_1RE1RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12929_04 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LE---_1RF1RG_1LC1RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RE---_1LF1LG_1RC1LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12929_05 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RE0LD_1LA---_0LF---_1LC0RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LE0RD_1RA---_0RF---_1RC0LG_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12929_06 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1LC0RF_1LG0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1RC0LF_1RG0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12929_07 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF0LD_1LC1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF0RD_1RC1RG_1RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12929_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF0LG_1LC0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF0RG_1RC0LE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12929_09 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF0RG_1LC1LB_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF0LG_1RC1RB_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12929_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF1LG_1LC0RE_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF1RG_1RC0LE_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12929_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_1LC1LG_1RE1RE_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1RC1RG_1LE1LE_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12929_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RF0LD_1LA---_0RF1LC_1LG1LA_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LF0RD_1RA---_0LF1RC_1RG1RA_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12929_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_1RF1LG_1LC1LG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_1LF1RG_1RC1RG_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12929_14 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RF0LD_1RE---_0LE1LA_1RG1LD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_0LF0RD_1LE---_0RE1RA_1LG1RD_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
