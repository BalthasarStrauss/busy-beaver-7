(* SBC7_6112.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6112) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6112_00 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LA1RD_0RE0LA_1LC1RA_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6112_01 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LA1RD_0RE0RB_1LC1RA_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6112_02 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1LE0LA_0RA---_1RG1LC_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1RE0RA_0LA---_1LG1RC_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6112_03 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1LE0LA_0RA0LG_1RE1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1RE0RA_0LA0RG_1LE1RC_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6112_04 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1LE0LA_0RA0RG_1RE1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1RE0RA_0LA0LG_1LE1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6112_05 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1LE0LA_0RA1LG_1RE1LC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1RE0RA_0LA1RG_1LE1RC_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6112_06 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1LE0LA_0RA1RB_1RE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1RE0RA_0LA1LB_1LE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6112_07 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1LE0LA_0RA1RG_1RE1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1RE0RA_0LA1LG_1LE1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6112_08 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1LE0LA_1RA---_1RG1LC_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1RE0RA_1LA---_1LG1RC_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6112_09 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1LE0LG_0RA1RB_1RE1LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1RE0RG_0LA1LB_1LE1RC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6112_10 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1LE0LG_0RA1RB_1RE1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1RE0RG_0LA1LB_1LE1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6112_11 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1RE0LA_0LA---_1RG1LC_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1LE0RA_0RA---_1LG1RC_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_6112_12 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1RE0LE_1RB---_1RG1LC_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1LE0RE_1LB---_1LG1RC_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6112_13 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LC_0RE1RG_1LF---_1RD0RG_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6112_14 : ~halts (TM_from_str "1RB0RF_0LC0LG_0LA1RD_0RE0RB_1LC1RA_0LE---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
