(* CTL7D_1123.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1123) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_00 : ~halts (TM_from_str "1RB1LE_1LC1LE_1LA0RD_1RC1LD_0LF0LG_---0RC_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RE_1RA0LD_1LC1RD_0RF0RG_---0LC_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_01 : ~halts (TM_from_str "1RB1LE_1LC1LF_0RD1RC_1LE1LG_1LA0LD_---0RC_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_0LD1LC_1RE1RG_1RA0RD_---0LC_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1123_02 : ~halts (TM_from_str "1RB1LE_1LC1LG_---1LD_0RE1RE_1LF1RD_0LA1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_---1RD_0LE1LE_1RF1LD_0RA1RB_0RD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_03 : ~halts (TM_from_str "1RB1LE_1LC1LG_0RD0LC_0LE0RE_1RD1RF_1LA1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_0LD0RC_0RE0LE_1LD1LF_1RA1LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_04 : ~halts (TM_from_str "1RB1LE_1LC1LG_0RG1RD_---1LA_1LF1RE_0LG1LB_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_0LG1LD_---1RA_1RF1LE_0RG1RB_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_05 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LA1RD_0RC1LE_---0LF_1RD0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1RA1LD_0LC1RE_---0RF_1LD0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_06 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LD0LC_1RE0LC_1LE1RF_0RD1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1RD0RC_1LE0RC_1RE1LF_0LD1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_07 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LD0LC_1RE0LC_1LF1RF_0RD1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1RD0RC_1LE0RC_1RF1LF_0LD1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_08 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LD0LC_1RE0LC_1RA1RF_0RD1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1RD0RC_1LE0RC_1LA1LF_0LD1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_09 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LD1LC_1RE---_0RF0RE_1LA0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_0RD1RC_1LE---_0LF0LE_1RA0RG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1123_10 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LG1LD_1RE0RG_---0RF_1RB1LA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1RG1RD_1LE0LG_---0LF_1LB1RA_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_11 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RD0LC_1LB0RB_---0LF_0LB0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1LD0RC_1RB0LB_---0RF_0RB0RG_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_12 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RD0LD_0LB0LE_1RF0LC_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1LD0RD_0RB0RE_1LF0RC_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_13 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LA0RD_1LF1RC_0LB---_1LG0RD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0RA0LD_1RF1LC_0RB---_1RG0LD_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_14 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LC1RD_1LA0RB_0LF0LG_1LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0RC1LD_1RA0LB_0RF0RG_1RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_15 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LE1LD_1LA1LA_0LF0LC_0RG1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0RE1RD_1RA1RA_0RF0RC_0LG1RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_16 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RF1LD_0LE1LG_1RC0LE_1RB0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0LF1RD_0RE1RG_1LC0RE_1LB0LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_17 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RF1LD_1RA1LG_1RC0LE_1RB0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0LF1RD_1LA1RG_1LC0RE_1LB0LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_18 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_0LG0RB_0LC0LF_---0LA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_0RG0LB_0RC0RF_---0RA_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_19 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LE1LD_1LC1LG_1RF0LA_---0RA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RE1RD_1RC1RG_1LF0RA_---0LA_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_20 : ~halts (TM_from_str "1RB1LE_1LC1RB_1RE0RD_1LF1RC_1LA0LF_0LC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1LE0LD_1RF1LC_1RA0RF_0RC1RG_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1123_21 : ~halts (TM_from_str "1RB1LE_1LC1RC_0RG1LD_0RA0LA_1LF1RB_1LC0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_0LG1RD_0LA0RA_1RF1LB_1RC0RE_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_22 : ~halts (TM_from_str "1RB1LE_1LC1RC_1LC0RD_1RA0LE_1RF0LD_1RG---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_1RC0LD_1LA0RE_1LF0RD_1LG---_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_23 : ~halts (TM_from_str "1RB1LE_1LC1RC_1LG0LD_1RE0LD_0RF0RA_1RB1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_1RG0RD_1LE0RD_0LF0LA_1LB1LA_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1123_24 : ~halts (TM_from_str "1RB1LE_1LC1RC_1LG0LD_1RE0LD_0RF0RF_1RB1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_1RG0RD_1LE0RD_0LF0LF_1LB1LA_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
