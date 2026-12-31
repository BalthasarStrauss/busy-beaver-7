(* SBC7_17935.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17935) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17935_00 : ~halts (TM_from_str "1RB---_1LC1RG_1RG0LD_1LE1RG_1LF0LF_0LC1RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LG0RD_1RE1LG_1RF0RF_0RC1LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17935_01 : ~halts (TM_from_str "1RB---_1RC0LC_0LC0RD_1RE1LG_0LF0RA_1LD0LF_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0RC0LD_1LE1RG_0RF0LA_1RD0RF_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17935_02 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LG_1LE0RE_0LF0RG_1RC1LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0LD0RG_1RE0LE_0RF0LG_1LC1RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17935_03 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_0LG1RB_1RF1LD_0LG0RA_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LE_0RG1LB_1LF1RD_0RG0LA_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17935_04 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RD_1LG0RE_0RF0LA_0LG1LB_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_0RD0LD_1RG0LE_0LF0RA_0RG1RB_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17935_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1LA_0LF0RE_0RG1LC_1RA0LC_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1RA_0RF0LE_0LG1RC_1LA0RC_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17935_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1LA_0LF0RE_0RG1LC_1RA0LC_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1RA_0RF0LE_0LG1RC_1LA0RC_1LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17935_07 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1LE_0RE0LG_1LF0RF_0LC0RG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1LD1RE_0LE0RG_1RF0LF_0RC0LG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17935_08 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RD_0LG0RE_0LG1LA_0RC0LE_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LD_0RG0LE_0RG1RA_0LC0RE_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17935_09 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_1RG1LE_1LC0RC_0LD1LA_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0RD0LF_1LG1RE_1RC0LC_0RD1RA_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17935_10 : ~halts (TM_from_str "1RB---_1RC0LG_0LD1LA_1RG1LE_1LF0RF_0LD0RC_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0RD1RA_1LG1RE_1RF0LF_0RD0LC_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17935_11 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_0RC1LA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17935_12 : ~halts (TM_from_str "1RB---_1RC0RD_0LD0LG_1RF0LE_1LC1LF_1RE0RB_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0RD0RG_1LF0RE_1RC1RF_1LE0LB_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17935_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RE_0RG1LE_0LF0LD_1RD1LE_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17935_14 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG1LE_0RF1RB_---0LC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
