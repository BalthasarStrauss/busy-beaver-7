(* SBC7_1347.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1347) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1347_00 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD0LE_1RC1LE_1LA1LF_0LA---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD0RE_1LC1RE_1RA1RF_0RA---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1347_01 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD0LE_1RC1LE_1LA1LF_0LA---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD0RE_1LC1RE_1RA1RF_0RA---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1347_02 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD0RA_1LE---_0LA1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD0LA_1RE---_0RA1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_1347_03 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD0RA_1LE0RB_0LG0LF_1LA---_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD0LA_1RE0LB_0RG0RF_1RA---_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1347_04 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD0RA_1RC1LE_0LA1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD0LA_1LC1RE_0RA1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1347_05 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD0RG_1LE---_0LA1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD0LG_1RE---_0RA1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1347_06 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD0RG_1RC1LE_0LA1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD0LG_1LC1RE_0RA1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_1347_07 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1LF_1LE---_1LF1LD_0LG0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1RF_1RE---_1RF1RD_0RG0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_1347_08 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1LF_1LE---_1RF1LD_0LG0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1RF_1RE---_1LF1RD_0RG0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_1347_09 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1LF_1LE---_1RF1LD_0LG0LC_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1RF_1RE---_1LF1RD_0RG0RC_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1347_10 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RC_1LE0RA_0LA1LF_1LA---_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LC_1RE0LA_0RA1RF_1RA---_0LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1347_11 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RC_1LE0RA_0LA1LF_1LA---_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LC_1RE0LA_0RA1RF_1RA---_0LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1347_12 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RC_1LE0RA_0LA1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LC_1RE0LA_0RA1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1347_13 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RC_1LE0RA_0LA1LF_1LA---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LC_1RE0LA_0RA1RF_1RA---_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1347_14 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RC_1LE0RG_0LA1LF_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1LC_1RE0LG_0RA1RF_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
