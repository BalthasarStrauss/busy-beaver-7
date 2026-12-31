(* SBC7_17747.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17747) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17747_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RD_0LE0RG_1RC1LF_0LB0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LD_0RE0LG_1LC1RF_0RB0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17747_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RG_0LE1RB_1RB1LF_0LB1LC_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LG_0RE1LB_1LB1RF_0RB1RC_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17747_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RE_0RG1LF_0LB1LG_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LE_0LG1RF_0RB1RG_0RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17747_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE1RG_1RB1LF_0LB1LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE1LG_1LB1RF_0RB1RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17747_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LG_0LE1RB_0RA1LF_0LB1RC_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RG_0RE1LB_0LA1RF_0RB1LC_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_17747_05 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1LG_1LE0RG_1LF0LA_1LC0RC_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1RG_1RE0LG_1RF0RA_1RC0LC_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G G E [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17747_06 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB1LE_1LF0RC_1LB0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB1RE_1RF0LC_1RB0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17747_07 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1LB1RG_1LF0LA_0LB1LB_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_1RB1LG_1RF0RA_0RB1RB_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17747_08 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LG_1LB0RG_1LF1LF_1LC1LB_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RG_1RB0LG_1RF1RF_1RC1RB_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17747_09 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RA_1LE1RD_0LG1LF_1LB1LB_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LA_1RE1LD_0RG1RF_1RB1RB_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17747_10 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE1RG_1LB1LC_1LA1RB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE1LG_1RB1RC_1RA1LB_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17747_11 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_0LE1RB_0RF1LC_0RG0LD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_0RE1LB_0LF1RC_0LG0RD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17747_12 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_0LE1RB_0RF1LC_1LB0LD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_0RE1LB_0LF1RC_1RB0RD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17747_13 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1LD1RE_0LF1LB_1LC0RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1RD1LE_0RF1RB_1RC0LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_17747_14 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RA_0LE0LA_1LF1LF_0LB0LF_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LA_0RE0RA_1RF1RF_0RB0RF_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.
