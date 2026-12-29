(* SBC7_4557.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4557) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_00 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB0RA_0LB1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB0LA_0RB1LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_01 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LB0LG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RB0RG_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_02 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LB0RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RB0LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_03 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LB0RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RB0LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_04 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LB0RG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RB0LG_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_05 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LB1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RB1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_06 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LB1LG_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RB1RG_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_07 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LB1RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RB1LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_08 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LB1RG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RB1LG_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_09 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LB1RG_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RB1LG_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_10 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LG0RE_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RG0LE_0LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_11 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LG0RE_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RG0LE_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_12 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LG0RF_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RG0LF_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_13 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LG1LC_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RG1RC_0LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4557_14 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LG1LC_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RG1RC_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
