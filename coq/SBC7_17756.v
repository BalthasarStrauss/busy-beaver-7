(* SBC7_17756.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17756) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17756_00 : ~halts (TM_from_str "1RB---_1LC0RF_0RF0LD_1LE1LA_0LC0LG_1RB1RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LF0RD_1RE1RA_0RC0RG_1LB1LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17756_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE0LG_0LB0LD_1RB1LA_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE0RG_0RB0RD_1LB1RA_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17756_02 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_0LB0LD_1RB1LF_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_0RB0RD_1LB1RF_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17756_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1RE1LD_0LG0LF_0LD1LE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1LE1RD_0RG0RF_0RD1RE_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17756_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LE_1RA0LG_0RD0RA_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE0RE_1LA0RG_0LD0LA_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17756_05 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LE1LG_0RB1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_0RE1RG_0LB1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=00 d1=10 d1a=11 *)
Lemma sbc7_17756_06 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1RD_1RC0RB_1LG0LF_1RD0LE_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1LD_1LC0LB_1RG0RF_1LD0RE_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [0;0] [1;0] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17756_07 : ~halts (TM_from_str "1RB---_1LC0RF_1LF1LD_1LE0LG_0LB0LD_1RB1LA_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RF1RD_1RE0RG_0RB0RD_1LB1RA_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17756_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_1LC0LG_0RG0RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_1RC0RG_0LG0LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17756_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0RB0RA_1LG0LF_0LC1LE_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_0LB0LA_1RG0RF_0RC1RE_1RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17756_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1LE1LG_0RF0LA_0RD1RB_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_1RE1RG_0LF0RA_0LD1LB_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17756_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1LE1LG_0RF1LG_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_1RE1RG_0LF1RG_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17756_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1LE1LG_0RF1RC_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_1RE1RG_0LF1LC_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_17756_13 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LC_1RE1LF_0RB0LA_0LE1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0RC_1LE1RF_0LB0RA_0RE1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17756_14 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1RC_0RA1RE_1LF0LF_1LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD1LC_0LA1LE_1RF0RF_1RB1RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
