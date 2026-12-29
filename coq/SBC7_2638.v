(* SBC7_2638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2638_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE0RA_1LA1LE_---1RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE0LA_1RA1RE_---1LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2638_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE0RA_1LA1LE_---1RG_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE0LA_1RA1RE_---1LG_1RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2638_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE0RG_1LA1LE_---0RG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE0LG_1RA1RE_---0LG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_2638_03 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE0RG_1LA1LE_---0RG_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE0LG_1RA1RE_---0LG_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2638_04 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE0RG_1LA1LE_---0RG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE0LG_1RA1RE_---0LG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2638_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE0RG_1LA1LE_---0RG_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE0LG_1RA1RE_---0LG_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2638_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE1LG_1LA0RA_0LC1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE1RG_1RA0LA_0RC1LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2638_07 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE1RG_1LA1LE_---1RG_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE1LG_1RA1RE_---1LG_1RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2638_08 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RF_0LE1RG_1RB1LC_0RC1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LF_0RE1LG_1LB1RC_0LC1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2638_09 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RF_0LE1RG_1RF1LC_0RC1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LF_0RE1LG_1LF1RC_0LC1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_2638_10 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_0LE0RG_1LA1LE_0RA0LF_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD---_0RE0LG_1RA1RE_0LA0RF_0RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_2638_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_0LE0RG_1LA1LE_0RA0LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD---_0RE0LG_1RA1RE_0LA0RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_2638_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_0LE0RG_1LA1LE_0RA1RB_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD---_0RE0LG_1RA1RE_0LA1LB_0RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_2638_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_0LE0RG_1LA1LE_0RA1RB_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD---_0RE0LG_1RA1RE_0LA1LB_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_2638_14 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_0LE0RG_1LA1LE_0RG0LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD---_0RE0LG_1RA1RE_0LG0RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
