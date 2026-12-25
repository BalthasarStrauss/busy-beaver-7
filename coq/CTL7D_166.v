(* CTL7D_166.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 166) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_166_00 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0LF_0RB0LE_0RC0LC_0LD0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD0RF_0LB0RE_0LC0RC_0RD0RG_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_01 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD1LF_1LB0RE_1LE0LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1LD1RF_1RB0LE_1RE0RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_02 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LD0LF_0RG1RE_1LF0LE_0RB1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LD_1RD0RF_0LG1LE_1RF0RE_0LB1RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_03 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD---_1RA1LE_1LD0LF_1RG0RD_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD---_1LA1RE_1RD0RF_1LG0LD_0RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_04 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD1RG_1RA1LE_1LD0LF_1RC0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD1LG_1LA1RE_1RD0RF_1LC0LD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_166_05 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0LA_1LE0LD_0RA0RF_0LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0RA_1RE0RD_0LA0LF_0RA0RG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_166_06 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0LB_1LE0LD_0RA1RG_0LA---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0RB_1RE0RD_0LA1LG_0RA---_1LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_166_07 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0LD_1LE1LF_1LC1RA_0RC0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD0RD_1RE1RF_1RC1LA_0LC0LA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_166_08 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0LC_1RE0RF_1RA1RF_0RD0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RD0RC_1LE0LF_1LA1LF_0LD0RG_1RE1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_09 : ~halts (TM_from_str "1RB1RF_0LC0LB_1LD0RB_1LE0LB_1RF0LB_1RG0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1RD0LB_1RE0RB_1LF0RB_1LG0LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_10 : ~halts (TM_from_str "1RB1RF_0LC0LB_1LD1LD_1LE0LB_1RF1RC_1RG0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1RD1RD_1RE0RB_1LF1LC_1LG0LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_11 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RB1LD_1LE0LB_1RF0LB_1RG0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1LB1RD_1RE0RB_1LF0RB_1LG0LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_12 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RB1LD_1LE0LB_1RF1RC_1RG0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1LB1RD_1RE0RB_1LF1LC_1LG0LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_13 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RC1LD_1RE1LG_1RF0RE_1RA0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1LC1RD_1LE1RG_1LF0LE_1LA0LC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_14 : ~halts (TM_from_str "1RB1RF_0LC0LD_0RA1LA_0LE1LD_1RD0LF_1RG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_0LA1RA_0RE1RD_1LD0RF_1LG0RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_15 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LA0LD_1LE---_1LB1RG_0RD0RE_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1RA0RD_1RE---_1RB1LG_0LD0LE_0RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_166_16 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LF1LD_1LE---_1LB0LB_0RB0LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1RF1RD_1RE---_1RB0RB_0LB0RG_1RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_166_17 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RE1LB_0RA1LG_1RB0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_0RD1RC_1LE1RB_0LA1RG_1LB0LB_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_18 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RA1LD_1LB0RG_1RG0LF_0LD---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_0LA1RD_1RB0LG_1LG0RF_0RD---_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_19 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA1LD_1LC0LB_1LD1RE_1RB1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_1RA1RD_1RC0RB_1RD1LE_1LB1LG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_20 : ~halts (TM_from_str "1RB1RF_0LC0RG_0LE1RD_0RC0RC_0LF1LE_0RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_0RE1LD_0LC0LC_0RF1RE_0LA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_166_21 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LF0RD_1LE0LE_1LB1RE_0RE1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1RF0LD_1RE0RE_1RB1LE_0LE1RD_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_166_22 : ~halts (TM_from_str "1RB1RF_0LC1RD_1LA1LC_---0RE_1LF0RG_0LG0LC_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LD_1RA1RC_---0LE_1RF0LG_0RG0RC_1LE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_166_23 : ~halts (TM_from_str "1RB1RF_0LC1RE_1LG0LD_1LA0RD_0RF---_1RC0RC_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_1RG0RD_1RA0LD_0LF---_1LC0LC_0RG0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_166_24 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RD_1LE0LC_1RA0RA_1RG0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LD_1RE0RC_1LA0LA_1LG0RG_1LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
