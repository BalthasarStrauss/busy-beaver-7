(* SBC7_12979.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12979) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12979_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LB_1LF1LE_0RF0LD_1LE1LA_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RB_1RF1RE_0LF0RD_1RE1RA_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12979_01 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_1RE0LF_0RF0RA_1LG0RD_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G A [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12979_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0LA1LE_1LF1LF_0LC0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0RA1RE_1RF1RF_0RC0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12979_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0LA1LE_1RD1LF_0LC0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0RA1RE_1LD1RF_0RC0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12979_04 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0LG_1LE0LB_1LF0RC_1RE0LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0RG_1RE0RB_1RF0LC_1LE0RA_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12979_05 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0LG_0LE1LE_0LC0RF_1LG0RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1LD0RG_0RE1RE_0RC0LF_1RG0LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12979_06 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0LG_0LE1LF_0LC0RF_1LG0RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1LD0RG_0RE1RF_0RC0LF_1RG0LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=101 *)
Lemma sbc7_12979_07 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LC_1LE0LC_0RB0LA_0LG0RF_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RC_1RE0RC_0LB0RA_0RG0LF_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12979_08 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RE_0LB1LA_0LC0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LE_0RB1RA_0RC0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12979_09 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RE_0LB1LA_0LC0RG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LE_0RB1RA_0RC0LG_0LD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12979_10 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1LA_0LB1LA_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1RA_0RB1RA_0RC0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12979_11 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1LG_0LB1LA_0LC0LG_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1RG_0RB1RA_0RC0RG_0LG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12979_12 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RE_1LE1LA_0LB0RA_0LG0RC_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LE_1RE1RA_0RB0LA_0RG0LC_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12979_13 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_0RE0RC_1LF1RB_0LG1RF_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12979_14 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LG_1LE1LG_0LA0LB_0LC1LE_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RG_1RE1RG_0RA0RB_0RC1RE_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
