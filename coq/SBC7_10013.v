(* SBC7_10013.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10013) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10013_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LA_1RA1RA_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RA_1LA1LA_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10013_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LA_1RA1RG_0LC0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RA_1LA1LG_0RC0LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10013_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LA_1RA1RG_0RD0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RA_1LA1LG_0LD0LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10013_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LG_1RA0RD_0RB0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RG_1LA0LD_0LB0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10013_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LG_1RA0RD_0RB1LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RG_1LA0LD_0LB1RF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10013_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LG_1RA0RD_0RB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RG_1LA0LD_0LB1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10013_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LG_1RA0RD_0RF0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RG_1LA0LD_0LF0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10013_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LG_1RA0RD_1RB0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RG_1LA0LD_1LB0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10013_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LG_1RA1RA_0LC0RE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RG_1LA1LA_0RC0LE_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10013_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LG_1RA1RA_0RB0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RG_1LA1LA_0LB0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10013_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LG_1RA1RA_0RF0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RG_1LA1LA_0LF0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10013_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LG_1RA1RA_1RB0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RG_1LA1LA_1LB0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10013_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE0LG_1RA1RF_1RB0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE0RG_1LA1LF_1LB0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10013_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE1LB_1RD1RA_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE1RB_1LD1LA_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10013_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1LE0LG_1RA0RA_0LB0RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_1RE0RG_1LA0LA_0RB0LG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
