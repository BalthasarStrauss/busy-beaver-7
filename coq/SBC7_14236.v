(* SBC7_14236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LD_1RE1LG_0RB---_0LD1LE_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RD_1LE1RG_0LB---_0RD1RE_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LD_1RE1LG_0RB---_0LD1LE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RD_1LE1RG_0LB---_0RD1RE_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_02 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LD_1RE1LG_0RB---_0LD1LE_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RD_1LE1RG_0LB---_0RD1RE_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LD_1RE1LG_0RB---_0LD1LE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RD_1LE1RG_0LB---_0RD1RE_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD1LB_1RE1LD_0RB1LG_0LD1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD1RB_1LE1RD_0LB1RG_0RD1RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD1LB_1RE1LG_0RB---_0LD1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD1RB_1LE1RG_0LB---_0RD1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_06 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD1LB_1RE1LG_0RB---_0LD1LE_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD1RB_1LE1RG_0LB---_0RD1RE_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD1LB_1RE1LG_0RB1LE_0LD1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD1RB_1LE1RG_0LB1RE_0RD1LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_08 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LE0LD_1LB1LG_1LA---_0LD1RA_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RE0RD_1RB1RG_1RA---_0RD1LA_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_09 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LE0LD_1LB1LG_1LA---_0LD1RA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RE0RD_1RB1RG_1RA---_0RD1LA_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_10 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LE0LD_1LB1LG_1RA---_0LD0RC_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RE0RD_1RB1RG_1LA---_0RD0LC_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LE0LD_1LB1LG_1RA---_0LD0RC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RE0RD_1RB1RG_1LA---_0RD0LC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14236_12 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LE0LD_1LB1LG_1RA---_0LD1RA_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RE0RD_1RB1RG_1LA---_0RD1LA_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14236_13 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LE0LD_1LB1LG_1RA---_0LD1RA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RE0RD_1RB1RG_1LA---_0RD1LA_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14236_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LE0RD_1RB1LC_1LA1LG_1LE1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RE0LD_1LB1RC_1RA1RG_1RE1LC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
