(* CTL7D_1892.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1892) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_00 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LA0RD_1RC0LE_1LD0RG_1RE---_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1RA0LD_1LC0RE_1RD0LG_1LE---_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_01 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RA1RD_1LE1LD_1LC0RB_---0LC_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1LA1LD_1RE1RD_1RC0LB_---0RC_0RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LD1LB_1RE---_0RB1RA_1RE0LG_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RD1RB_1LE---_0LB1LA_1LE0RG_1RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_0RE0LD_1LA1RE_1RF1LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_0LE0RD_1RA1LE_1LF1RG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA1LG_1RA0LG_1RB1RB_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA1RG_1LA0RG_1LB1LB_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_05 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD1LA_1LG0RE_1LC1RE_---0LC_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD1RA_1RG0LE_1RC1LE_---0RC_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_06 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RD1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LD1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LA1LA_0RG1RE_1RB0RB_1LC0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RA1RA_0LG1LE_1LB0LB_1RC0RE_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_08 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RE0LD_1RC0LF_0RA0LD_0LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LE0RD_1LC0RF_0LA0RD_0RD0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_1LA0LG_0RB1RE_0LD0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA0RD_1RA0RG_0LB1LE_0RD0RC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1892_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RD0LB_0RE0RC_1RA0RG_0LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LD0RB_0LE0LC_1LA0LG_0RA0RF_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_11 : ~halts (TM_from_str "1RB1LF_1LC1RF_0LD0LC_1RD1RE_1LE0LA_1LG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_0RD0RC_1LD1LE_1RE0RA_1RG0LB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_12 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD1LC_1RE1LA_1LC0LG_1RB0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD1RC_1LE1RA_1RC0RG_1LB0RE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_13 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD1RE_1LA0LD_1RB0RB_0LG0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD1LE_1RA0RD_1LB0LB_0RG0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_14 : ~halts (TM_from_str "1RB1LF_1RC1LC_0RD0LB_1RE0LA_0LA1LE_1LD1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_0LD0RB_1LE0RA_0RA1RE_1RD1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_15 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LF_1LE1LD_1RA0LC_1RG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RF_1RE1RD_1LA0RC_1LG0LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1892_16 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RG_---1LB_1RA0LF_1LB1LA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LG_---1RB_1LA0RF_1RB1RA_0LD0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_17 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1LE_1LE0RA_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1RE_1RE0LA_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_18 : ~halts (TM_from_str "1RB1LG_0LC0RA_1RE0RD_1LB---_0RF0LA_0LG1RA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_1LE0LD_1RB---_0LF0RA_0RG1LA_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_19 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA1LD_0LE---_1LB0RE_0RG1LG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA1RD_0RE---_1RB0LE_0LG1RG_0RE0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_20 : ~halts (TM_from_str "1RB1LG_0LC0RG_---0RD_1LE0RE_0LF0LA_1LA1RF_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LG_---0LD_1RE0LE_0RF0RA_1RA1LF_1LC1RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1892_21 : ~halts (TM_from_str "1RB1LG_0LC1RF_---1LD_1LE0LA_0RF1LB_1RB0LG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_---1RD_1RE0RA_0LF1RB_1LB0RG_1RA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1892_22 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD1RA_1LE0RF_0LA0LD_0LE---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1LD1LA_1RE0LF_0RA0RD_0RE---_1LG0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_23 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RF_1LE---_0LA1LD_0RB0LA_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD1LF_1RE---_0RA1RD_0LB0RA_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1892_24 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LA_1LE0RB_1LA---_0LE1LB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RA_1RE0LB_1RA---_0RE1RB_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
