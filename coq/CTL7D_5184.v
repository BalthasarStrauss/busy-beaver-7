(* CTL7D_5184.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5184) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_00 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD1LF_0RF1LE_0LC0LD_1RE1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RD1RF_0LF1RE_0RC0RD_1LE1RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_01 : ~halts (TM_from_str "1RB0RC_0LC0LG_1LD1LC_1RE0LG_---0RF_1RE1RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_1RD1RC_1LE0RG_---0LF_1LE1LG_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_02 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD1RG_1LE1LE_1LF1LE_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD1LG_1RE1RE_1RF1RE_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_03 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD1RG_1LE1RE_1LF1LE_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD1LG_1RE1LE_1RF1RE_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_04 : ~halts (TM_from_str "1RB0RC_0RC1LA_0RD0RF_1LE0LG_0LF---_1LG0LB_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RA_0LD0LF_1RE0RG_0RF---_1RG0RB_1LC0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_05 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RF1LD_0LE1LG_0LB1RE_0RE1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LF1RD_0RE1RG_0RB1LE_0LE1LC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_06 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_0RA1LE_1RB0LD_1RG1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_0LA1RE_1LB0RD_1LG1RG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_---1RD_1RA1RE_0LF0RG_1LG1LF_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_---1LD_1LA1LE_0RF0LG_1RG1RF_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_08 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE0LG_1LA1LB_1LC1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE0RG_1RA1RB_1RC1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5184_09 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_1LA1LB_1LC1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_1RA1RB_1RC1LA_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_10 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RE0LD_0LC1RB_0RF---_0RG1RA_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LE0RD_0RC1LB_0LF---_0LG1LA_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_11 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RD1RA_1LE1LA_0RA1LF_0RB---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LD1LA_1RE1RA_0LA1RF_0LB---_1RD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5184_12 : ~halts (TM_from_str "1RB0RC_1RC0LB_1RD1RC_1LE0RF_0LF1LE_0RG1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RB_1LD1LC_1RE0LF_0RF1RE_0LG1LA_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5184_13 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD0RA_1LE0LD_1RE1LF_1RA0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_1RD0LA_1RE0RD_1LE1RF_1LA0RG_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5184_14 : ~halts (TM_from_str "1RB0RC_1RC0RG_0LD0RB_1RE0RD_1LF0RF_0LA0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_0RD0LB_1LE0LD_1RF0LF_0RA0RF_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_15 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RA_1RA0LE_0LC0LD_0RG0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD1LA_1LA0RE_0RC0RD_0LG0RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_16 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD0LC_0LE1RF_0RG0LB_0LG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LD0RC_0RE1LF_0LG0RB_0RG---_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_17 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LB_1RE1LG_0RE1RF_0LB0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RB_1LE1RG_0LE1LF_0RB0RA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_18 : ~halts (TM_from_str "1RB0RD_1LC1LC_0RE1LD_1LC0LB_1RF1LE_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_0LE1RD_1RC0RB_1LF1RE_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_19 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF1LD_1RE0LB_0LF1LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF1RD_1LE0RB_0RF1RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_20 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LE0LD_1LB1RE_1LF0LC_1LG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0RE0RD_1RB1LE_1RF0RC_1RG0LB_1RA---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5184_21 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RA0LD_1RA1LE_0LF0LC_0LG1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LA0RD_1LA1RE_0RF0RC_0RG1RA_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5184_22 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LA0LD_0RE1LE_0LF1RF_1RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RA0RD_0LE1RE_0RF1LF_1LA1RG_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_23 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0RG_0LF1RE_1RF1LF_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD0LG_0RF1LE_1LF1RF_0RA0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5184_24 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD1RG_0LF1RE_1RF1LF_0LA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD1LG_0RF1LE_1LF1RF_0RA0RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
