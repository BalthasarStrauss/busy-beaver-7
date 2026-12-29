(* SBC7_3972.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3972) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3972_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RF_1LD1RB_0LC0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LF_1RD1LB_0RC0RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3972_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RF_1LD1RB_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LF_1RD1LB_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3972_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RG_0LD1RB_1LD0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LG_0RD1LB_1RD0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3972_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RG_0LD1RB_1LD0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LG_0RD1LB_1RD0LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3972_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RG_1LD1RB_0LC1RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LG_1RD1LB_0RC1LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3972_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RG_1LD1RB_0LC1RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LG_1RD1LB_0RC1LE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3972_06 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RG_1LD1RB_0LC1RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LG_1RD1LB_0RC1LE_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3972_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RG_1LD1RB_0LC1RE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LG_1RD1LB_0RC1LE_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3972_08 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LA_1LD1RB_0LC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1RA_1RD1LB_0RC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3972_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LB_1LD1RB_0LC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1RB_1RD1LB_0RC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3972_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LB_1LD1RB_0LC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1RB_1RD1LB_0RC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3972_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LD_1LD1RB_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1RD_1RD1LB_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3972_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LD_1LG1RB_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1RD_1RG1LB_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3972_13 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LG_1LD1RB_0LC1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1RG_1RD1LB_0RC1LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3972_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LG_1RA1RB_0LC0LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1RG_1LA1LB_0RC0RD_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
