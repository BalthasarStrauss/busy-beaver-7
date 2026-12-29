(* SBC7_2632.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2632) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_2632_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1LA_0LE0RA_1LA1RE_0RG---_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_2632_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1LA_1LE0RA_1LA1LE_---1RG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1RA_1RE0LA_1RA1RE_---1LG_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_2632_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1LA_1LE0RA_1LA1LE_---1RG_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1RA_1RE0LA_1RA1RE_---1LG_1LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_2632_03 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1LC_0LE0RA_1LA1LE_1RB0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1RC_0RE0LA_1RA1RE_1LB0LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_2632_04 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1LC_0LE0RF_1LA1LE_1RB0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1RC_0RE0LF_1RA1RE_1LB0LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2632_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1LG_1LE0RA_1LA0LE_1LE1RC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1RG_1RE0LA_1RA0RE_1RE1LC_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2632_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1LG_1LE0RA_1LA0LE_1LE1RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1RG_1RE0LA_1RA0RE_1RE1LC_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2632_07 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1LG_1LE0RA_1LA1LE_1RD1RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1RG_1RE0LA_1RA1RE_1LD1LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2632_08 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_0RE1LC_1LA0RG_1LC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_2632_09 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RC_0LE0RA_1LA1LE_1LB0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1LC_0RE0LA_1RA1RE_1RB0LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_2632_10 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RC_0LE0RA_1LA1LE_1RC0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1LC_0RE0LA_1RA1RE_1LC0LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2632_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RC_1LE0RA_0LA1LF_1LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1LC_1RE0LA_0RA1RF_1RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2632_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RC_1LE0RA_0LA1LF_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1LC_1RE0LA_0RA1RF_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2632_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RC_1LE0RA_0RF1LF_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1LC_1RE0LA_0LF1RF_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2632_14 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RC_1LE0RA_1LA0LE_0RG1LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1LC_1RE0LA_1RA0RE_0LG1RB_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
