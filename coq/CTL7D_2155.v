(* CTL7D_2155.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2155) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_00 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_1LB0LE_0LD0RF_1RD---_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_1RB0RE_0RD0LF_1LD---_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_01 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_1LB0LE_0LD0RF_1RD---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_1RB0RE_0RD0LF_1LD---_1RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_1LB0RB_1LB0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_1RB0LB_1RB0RF_1RE1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_03 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_1LB1RB_1LB0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_1RB1LB_1RB0RF_1RE1RE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_1LB1RB_1LB0LF_1RF1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_1RB1LB_1RB0RF_1LF1RE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_05 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_1LE0LA_1LB0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_1RE0RA_1RB0RF_1RE1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_06 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_1LE0RB_1LB0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_1RE0LB_1RB0RF_1RE1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_07 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LC0RD_1LE---_1LF1LA_1RE0LB_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0RC0LD_1RE---_1RF1RA_1LE0RB_0LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_08 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LD---_---1LE_1RA1LF_0LG0RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0RD---_---1RE_1LA1RF_0RG0LG_1LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_09 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LD---_1LE0RC_1RA1LF_0LG0RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0RD---_1RE0LC_1LA1RF_0RG0LG_1LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_10 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LD0RA_1RE1LD_1LB0RB_1RD0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0RD0LA_1LE1RD_1RB0LB_1LD0RB_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_11 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LD0RB_1RC1LE_1LD0LD_1RA0RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0RD0LB_1LC1RE_1RD0RD_1LA0LF_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_12 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LD0RE_1LF1LE_1RA1LC_0LE0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0RD0LE_1RF1RE_1LA1RC_0RE0LB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_13 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0LD_1RE0LB_1LF0LA_1RG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD0RD_1LE0RB_1RF0RA_1LG1RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2155_14 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0RA_0RE0RB_0LE1LB_0LA1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD0LA_0LE0LB_0RE1RB_0RA1RF_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_15 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_1RE0LB_1LB1RA_1LD1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD1RC_1LE0RB_1RB1LA_1RD1RB_1LE---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_16 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LF_1RE0RG_1LF0RA_1RC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD1RF_1LE0LG_1RF0LA_1LC0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_17 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1RA_1RE1LF_0LD1RA_1LB0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD1LA_1LE1RF_0RD1LA_1RB0RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_18 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1RE_1LB1RB_1RD0RA_0LA1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD1LE_1RB1LB_1LD0LA_0RA1RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_19 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD---_0LB1LE_0LF1LD_1LG1LE_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD---_0RB1RE_0RF1RD_1RG1RE_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_20 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0LB_1RE0LC_1RF0RA_1LD0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0RB_1LE0RC_1LF0LA_1RD0LD_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_21 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0LD_1RA0LE_1RA0RF_0LC1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0RD_1LA0RE_1LA0LF_0RC1RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_22 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RB_0RF0LE_1RD1LB_1RA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LB_0LF0RE_1LD1RB_1LA0RE_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_23 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RB_0RF0LE_1RD1LB_1RA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LB_0LF0RE_1LD1RB_1LA0RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2155_24 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_1LA0LE_1RB1LA_0RD1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_1RA0RE_1LB1RA_0LD1LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
