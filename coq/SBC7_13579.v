(* SBC7_13579.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13579) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13579_00 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0LF_1LE0RE_0LB1LC_0LG---_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0RF_1RE0LE_0RB1RC_0RG---_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13579_01 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0LF_1LE0RE_0LB1LC_0LG---_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0RF_1RE0LE_0RB1RC_0RG---_1LF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13579_02 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0LF_1LE0RE_0LB1RC_0LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0RF_1RE0LE_0RB1LC_0RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13579_03 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0LF_1LE0RE_0LB1RC_0LG---_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0RF_1RE0LE_0RB1LC_0RG---_1LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13579_04 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0LF_1LE0RE_0LB1RC_0LG---_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0RF_1RE0LE_0RB1LC_0RG---_1LE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13579_05 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0LF_1LE0RE_0LB1RC_0LG---_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0RF_1RE0LE_0RB1LC_0RG---_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13579_06 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0RB_0LE0LG_1LF0LC_1RC1LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0LB_0RE0RG_1RF0RC_1LC1RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13579_07 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE0RE_0LB1LC_0LG---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE0LE_0RB1RC_0RG---_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A F [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13579_08 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE0RE_0LB1LC_0LG---_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE0LE_0RB1RC_0RG---_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A F [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13579_09 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE0RE_0LB1LC_0LG---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE0LE_0RB1RC_0RG---_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A F [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13579_10 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE1RC_0LB---_0LG0RD_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE1LC_0RB---_0RG0LD_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B C [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13579_11 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE1RC_0LB---_0LG0RF_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE1LC_0RB---_0RG0LF_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B C [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13579_12 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LG_1LE0RE_0LB1LF_0RD0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RG_1RE0LE_0RB1RF_0LD0RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13579_13 : ~halts (TM_from_str "1RB0LC_1RC1LA_1LD0LE_1LE0RE_0LG0RF_0RD---_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_1RD0RE_1RE0LE_0RG0LF_0LD---_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13579_14 : ~halts (TM_from_str "1RB0LC_1RC1LA_1RD0LD_0RE0LF_1LA1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
