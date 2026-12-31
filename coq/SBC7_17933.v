(* SBC7_17933.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17933) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17933_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LA0LD_1LE0LD_1LB0LF_1RB0RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA0RD_1RE0RD_1RB0RF_1LB0LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17933_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LA0LD_1LE0LD_1LB0LF_1RB0RG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA0RD_1RE0RD_1RB0RF_1LB0LG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17933_02 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0RE0LF_1LA0LD_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0LE0RF_1RA0RD_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17933_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE0LB_1LC0RB_0LG1RF_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_1LE0RB_1RC0LB_0RG1LF_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17933_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE0LF_0RA0RF_1LC0RG_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_1LE0RF_0LA0LF_1RC0LG_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17933_05 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_0RB0RA_1RB1LG_1RC1LF_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0RD_0LB0LA_1LB1RG_1LC1RF_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17933_06 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_1LE---_1RB0LF_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0RD_1RE---_1LB0RF_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17933_07 : ~halts (TM_from_str "1RB---_1LC0RF_1LF0LD_1LE0LD_1LB0LA_1RB0RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RF0RD_1RE0RD_1RB0RA_1LB0LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17933_08 : ~halts (TM_from_str "1RB---_1LC0RF_1LF0LD_1LE0LD_1LB0LA_1RB0RG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RF0RD_1RE0RD_1RB0RA_1LB0LG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17933_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1LD_1LE0LG_0LB0LD_1RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB1RD_1RE0RG_0RB0RD_1LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17933_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1LD_1LE1LG_0LB0LD_1RB1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB1RD_1RE1RG_0RB0RD_1LB1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17933_11 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RC_1RE1LF_0RB0LG_0LE0LA_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0LC_1LE1RF_0LB0RG_0RE0RA_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17933_12 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0RB1LE_0LF0LC_1LA0RA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0LB1RE_0RF0RC_1RA0LA_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17933_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0RB1LE_0LF0LC_1LA0RA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0LB1RE_0RF0RC_1RA0LA_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17933_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0RB1LE_0LF0LC_1LA0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0LB1RE_0RF0RC_1RA0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
