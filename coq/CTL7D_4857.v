(* CTL7D_4857.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4857) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4857_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0LC_1RE1LG_0RA1RF_1RE---_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD0RC_1LE1RG_0LA1LF_1LE---_0RC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE1RD_0RG1RC_---0LA_1LA1LC_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE1LD_0LG1LC_---0RA_1RA1RC_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE1RD_0RG1RC_---0LA_1LA1LC_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE1LD_0LG1LC_---0RA_1RA1RC_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4857_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RD1LD_0RE1RF_0LC1LA_1RB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LD1RD_0LE1LF_0RC1RA_1LB0RG_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_04 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RB1LD_1RE0LG_---1RF_1LA1RB_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LB1RD_1LE0RG_---1LF_1RA1LB_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1RB_1RE0LG_0RB0RF_1LA0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1LB_1LE0RG_0LB0LF_1RA0RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LD_1LA0RE_0LA1RC_---1LG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RD_1RA0LE_0RA1LC_---1RG_0RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LD_1LA0RE_0LA1RC_---1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RD_1RA0LE_0RA1LC_---1RG_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4857_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_0LE1LA_0RF0LG_1RB1LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_0RE1RA_0LF0RG_1LB1RD_1LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LE1LG_1RF0RD_0RD0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RE1RG_1LF0LD_0LD0LA_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_---0LD_1RE1LD_0RD1RA_1LD1LA_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---0RD_1LE1RD_0LD1LA_1RD1RA_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_11 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RG1LD_1RD0LE_---0LF_1LB1LA_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LG1RD_1LD0RE_---0RF_1RB1RA_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_12 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RA1LD_0LE1LG_0RB0LE_---1RE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LA1RD_0RE1RG_0LB0RE_---1LE_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_13 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RA0LD_0LE0LD_1RE0RA_0LG1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0LA0RD_0RE0RD_1LE0LA_0RG1RD_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_14 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RB1LD_0RE1LG_1LF1RE_1LC1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LB1RD_0LE1RG_1RF1LE_1RC1RA_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_15 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LB1RC_0RC1LE_---1LA_1LG1LA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RB1LC_0LC1RE_---1RA_1RG1RA_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_16 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD1LC_1RE0LB_1RA0RF_1RG0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD1RC_1LE0RB_1LA0LF_1LG0LD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_17 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RB1LD_1LE0RA_1LA0LC_0LG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LB1RD_1RE0LA_1RA0RC_0RG1LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_18 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RB_0RB1RE_1LB1LA_1LG1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LB_0LB1LE_1RB1RA_1RG1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_19 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RA_1LE1LF_1RG1LD_0LG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD1LA_1RE1RF_1LG1RD_0RG0LB_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LC0RD_1RE---_1LF0RF_1LA0LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RC0LD_1LE---_1RF0LF_1RA0RG_1RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_21 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RG_1LE---_1LA1RC_0LE0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LG_1RE---_1RA1LC_0RE0RG_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_22 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RB_1LE0RG_1LF0LE_1LA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LB_1RE0LG_1RF0RE_1RA0RD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_23 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RA_1LE1LD_0LA0LC_1LG0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD0LA_1RE1RD_0RA0RC_1RG0RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4857_24 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RA_1LE1LD_1LA0LE_1LE0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LA_1RE1RD_1RA0RE_1RE0RG_1LF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
