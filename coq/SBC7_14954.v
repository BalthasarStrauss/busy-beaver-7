(* SBC7_14954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14954_00 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD1LA_1LG1RA_0LF1RC_0RD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD1RA_1RG1LA_0RF1LC_0LD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_14954_01 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD---_1LA0RA_1RG1LF_1RE0LF_0LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14954_02 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD0LF_1LA1LG_0LC1LF_0LB---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1LD0RF_1RA1RG_0RC1RF_0RB---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14954_03 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD0LG_1LA1LF_0LC1LF_0LB0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1LD0RG_1RA1RF_0RC1RF_0RB0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14954_04 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD0LG_1LA1LG_0LC1LF_0LB---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RE_1LD0RG_1RA1RG_0RC1RF_0RB---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_14954_05 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD0RG_0LA0RB_1LF0LD_0LB1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14954_06 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG0LC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG0RC_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14954_07 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD---_1LE0RE_0LB0RE_0LG1LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD---_1RE0LE_0RB0LE_0RG1RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14954_08 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD---_1LE1LA_0LB0RA_0LG0RA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD---_1RE1RA_0RB0LA_0RG0LA_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14954_09 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD---_1LE1LA_0LB0RC_0LG0RA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD---_1RE1RA_0RB0LC_0RG0LA_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14954_10 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD---_1LE1LA_0LB1LC_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD---_1RE1RA_0RB1RC_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14954_11 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD---_1LE1LG_0LB0RE_0LG0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD---_1RE1RG_0RB0LE_0RG0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14954_12 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD---_1LE1LG_0LB1RC_0LG0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD---_1RE1RG_0RB1LC_0RG0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14954_13 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14954_14 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
