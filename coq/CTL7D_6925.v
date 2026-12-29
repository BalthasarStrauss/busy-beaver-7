(* CTL7D_6925.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6925) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_1LA0LC_1RF0RG_1RC1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_1RA0RC_1LF0LG_1LC1LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6925_01 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD---_1RG1LE_0LF1RE_0RG1LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD---_1LG1RE_0RF1LE_0LG1RF_0LA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_02 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD1RF_1RE1RC_1LA1LE_0RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD1LF_1LE1LC_1RA1RE_0LG1LB_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_03 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RD0LB_1LA0LE_1RF1LC_0RF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RF_1LD0RB_1RA0RE_1LF1RC_0LF1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_04 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RC0RD_1LB1RD_1LF0LC_0LB0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0RC_0RB0RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_05 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RC0RD_1LB1RD_1LF0RF_0LB0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0LF_0RB0RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_06 : ~halts (TM_from_str "1RB0LE_0LC1RD_0RG0RD_1LA0RG_1RF1LF_0LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_0LG0LD_1RA0LG_1LF1RF_0RA0RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_07 : ~halts (TM_from_str "1RB0LE_0RC0LE_0LD0RD_1LE0LG_1RB0RF_1RA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_0RD0LD_1RE0RG_1LB0LF_1LA1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6925_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RA_0LA0LC_1LF1RC_1LG0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LA_0RA0RC_1RF1LC_1RG0RB_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_1LA1RG_1LA0LF_1RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_1RA1LG_1RA0RF_1LG0RD_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LG_1RE---_1LF1LE_1LA1RF_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RG_1LE---_1RF1RE_1RA1LF_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_11 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0RD_1LA1LG_1LC1LC_0LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0RD0LD_1RA1RG_1RC1RC_0RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_12 : ~halts (TM_from_str "1RB0LE_0RC1LG_0LD0RD_1LA1LF_1LF1LC_1RA---_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_0RD0LD_1RA1RF_1RF1RC_1LA---_0RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_13 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RF_1LE0LB_1LA1LD_0RG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LF_1RE0RB_1RA1RD_0LG1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_14 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RF_1LB0LD_1LG1LD_0RB---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1LF_1RB0RD_1RG1RD_0LB---_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_15 : ~halts (TM_from_str "1RB0LE_1LC0LC_1LD0LB_0RA0LF_1RE1RF_0RF1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1RD0RB_0LA0RF_1LE1LF_0LF1LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_16 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RE0LD_0RB1LA_0LA0RF_0RF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LE0RD_0LB1RA_0RA0LF_0LF1LG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_17 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LD1LC_1RE1LF_0RA1RE_0LC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RE_1RD1RC_1LE1RF_0LA1LE_0RC1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6925_18 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_0RB0LD_0RF0LG_1LE1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RA0LD_0LB0RD_0LF0RG_1RE1LD_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_19 : ~halts (TM_from_str "1RB0LE_1LC0RE_---0RD_1LA0LD_0RF0LG_1LG1RF_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_---0LD_1RA0RD_0LF0RG_1RG1LF_0RD0LC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6925_20 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RD0LC_1LA0RG_1RA1LF_---0LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1LD0RC_1RA0LG_1LA1RF_---0RG_1RC0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_21 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RF1LD_0RA0RF_0LB---_1RE1RD_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1LF1RD_0LA0LF_0RB---_1LE1LD_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_22 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RE0RD_0LC1RC_1LF0LG_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LE0LD_0RC1LC_1RF0RG_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_23 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RD1RB_1LE1RG_0LB1LF_---1LA_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1LD1LB_1RE1LG_0RB1RF_---1RA_0LE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6925_24 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RE1RD_1RA1RC_1LA1LF_0RA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LE1LD_1LA1LC_1RA1RF_0LA0LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
