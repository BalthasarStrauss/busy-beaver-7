(* SBC7_14322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14322_00 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RE0RD_1LB0LF_0LE1LA_1RC---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1LE0LD_1RB0RF_0RE1RA_1LC---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14322_01 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RE0RD_1LB0RE_0LE1LA_1RC---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1LE0LD_1RB0LE_0RE1RA_1LC---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14322_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF0RD_0LE0RA_0RB1RG_0RG---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14322_03 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF1LD_0LE0RA_0RB1RB_0RG---_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14322_04 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF1LD_0LE0RA_0RB1RB_0RG---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14322_05 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF1LD_0LE0RA_0RB1RG_0RG---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14322_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF1RD_0LE0RA_0RB1LD_0RG---_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14322_07 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LA0LD_1RE---_1RF0LC_1LB1RB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RA0RD_1LE---_1LF0RC_1RB1LB_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14322_08 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14322_09 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14322_10 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14322_11 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14322_12 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE0RD_1RC1LB_1RB0LF_1LA---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RE0LD_1LC1RB_1LB0RF_1RA---_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14322_13 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE0RD_1RC1LB_1RB0LF_1LA---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RE0LD_1LC1RB_1LB0RF_1RA---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14322_14 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LE0RD_1RC1RA_1LF1LE_1RC0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_1RE0LD_1LC1LA_1RF1RE_1LC0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
