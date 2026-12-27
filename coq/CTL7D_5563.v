(* CTL7D_5563.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5563) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_00 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE0LD_1LA1RG_0LC1LF_1RF1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RE0RD_1RA1LG_0RC1RF_1LF1LB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5563_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RF0RD_1LA1LE_1LD---_1LG0RG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LF0LD_1RA1RE_1RD---_1RG0LG_0RA0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_1LB0LC_1RB0RF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_1RB0RC_1LB0LF_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_03 : ~halts (TM_from_str "1RB0LG_1LC1LG_1RE0LD_1LE---_1RF1LB_1LD1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_1LE0RD_1RE---_1LF1RB_1RD1LG_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5563_04 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LF0LD_1LA1LE_0RB0LE_0LA---_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RF0RD_1RA1RE_0LB0RE_0RA---_1RC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_05 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD0RA_0LE0LD_1LF0RE_0RC1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0LD0LA_0RE0RD_1RF0LE_0LC1RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_06 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD0RF_---1LE_1RG0LA_0RB1RF_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1RD0LF_---1RE_1LG0RA_0LB1LF_1RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RB_---1LE_1LF1LE_0RB0LA_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0LB_---1RE_1RF1RE_0LB0RA_0RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_08 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD1LE_1LE1RD_1LF1LA_---0LB_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_0LD1RE_1RE1LD_1RF1RA_---0RB_1LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_09 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD0RB_1RB0LE_1LA1LF_0RD---_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD0LB_1LB0RE_1RA1RF_0LD---_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_10 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RG_0RG0LE_---0LF_1LC1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LG_0LG0RE_---0RF_1RC1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_11 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_1LE0LB_1RF1RB_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_1RE0RB_1LF1LB_0LG1LA_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_12 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LE1LA_0RC0LA_0LF1LF_1LG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LD_1RE1RA_0LC0RA_0RF1RF_1RG0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_13 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LE_1LE0LC_1LA1LF_1LG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RE_1RE0RC_1RA1RF_1RG0RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_14 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LF1LD_0RE1RG_1LA0LB_0LE0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_1RF1RD_0LE1LG_1RA0RB_0RE0RC_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_15 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_1LE0LE_1RB0LF_0LC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_1RE0RE_1LB0RF_0RC1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_16 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0LE0LG_0RF1RA_0RB---_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0RE0RG_0LF1LA_0LB---_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_17 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RB0LE_1LF---_1RA0LG_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0LB0RE_1RF---_1LA0RG_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_18 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE0RD_1LF---_0LC0LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE0LD_1RF---_0RC0RE_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_19 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE0RF_1LF---_0LC0LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE0LF_1RF---_0RC0RE_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_20 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE1RB_1LF---_0LC0LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE1LB_1RF---_0RC0RE_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0RD_1LE1RD_0LG1LF_1RD0LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_---0LD_1RE1LD_0RG1RF_1LD0RE_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_---1RD_1LD0LE_1LG0LF_1RD1LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_---1LD_1RD0RE_1RG0RF_1LD1RE_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_23 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1RG_1LF---_0LC0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1LG_1RF---_0RC0RE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5563_24 : ~halts (TM_from_str "1RB0RA_1LC1RD_0RD1LC_1LA0LE_1LF1RD_1LG---_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_0LD1RC_1RA0RE_1RF1LD_1RG---_0RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
