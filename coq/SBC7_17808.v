(* SBC7_17808.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17808) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17808_00 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF1LC_1RA1RB_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF1RC_1LA1LB_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17808_01 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF1LC_1RB1RB_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF1RC_1LB1LB_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17808_02 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1RE0LG_0RF1LF_1LG1RB_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1LE0RG_0LF1RF_1RG1LB_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17808_03 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LC_1LE0LA_1LE0LF_1LG1LB_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RC_1RE0RA_1RE0RF_1RG1RB_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17808_04 : ~halts (TM_from_str "1RB---_0RC0RG_1LC0LD_1RB0LE_1LF0RF_1LD1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RC0RD_1LB0RE_1RF0LF_1RD1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17808_05 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LC_1LE1LD_1RG1LF_0LD1LA_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RC_1RE1RD_1LG1RF_0RD1RA_1LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17808_06 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0LG_0LE0LC_1LB0RF_1RE1LF_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD0RG_0RE0RC_1RB0LF_1LE1RF_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17808_07 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0RF_0LE0RG_0RA1LC_0LD1LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD0LF_0RE0LG_0LA1RC_0RD1RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17808_08 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB1LF_1RB0RC_1LG0LA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB1RF_1LB0LC_1RG0RA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17808_09 : ~halts (TM_from_str "1RB---_0RC1LD_0LD0RA_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0RD0LA_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17808_10 : ~halts (TM_from_str "1RB---_0RC1LD_0LD0RF_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0RD0LF_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17808_11 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_1LE1RG_0RE1LF_0LB0LA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LB_1RE1LG_0LE1RF_0RB0RA_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17808_12 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_1LE1RG_0RG1LF_0LB0LA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LB_1RE1LG_0LG1RF_0RB0RA_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17808_13 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_1LE1RG_1RC1LF_0LB0LA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LB_1RE1LG_1LC1RF_0RB0RA_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17808_14 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB---_1LF0LG_0RG0LB_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB---_1RF0RG_0LG0RB_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B E [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
