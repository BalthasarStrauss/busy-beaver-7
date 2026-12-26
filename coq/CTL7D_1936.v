(* CTL7D_1936.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1936) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_00 : ~halts (TM_from_str "1RB0RA_0LC0RE_0LF1LD_0LE0LA_1RA0LC_---1LG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_0RF1RD_0RE0RA_1LA0RC_---1RG_0LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1936_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE1LG_0LC1RE_1LG1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE1RG_0RC1LE_1RG1RA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD1LB_1LE0LG_1RF0LB_0LA1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1RD1RB_1RE0RG_1LF0RB_0RA1LF_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1936_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD0LB_0LA1RE_0RD0RF_0LD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LD0RB_0RA1LE_0LD0LF_0RD0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RE0LD_1LC0LC_1RF0RC_0RG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1LE0RD_1RC0RC_1LF0LC_0LG1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1936_05 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RD1RC_1LE1RG_1LF0LF_1RC0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0LD1LC_1RE1LG_1RF0RF_1LC0RE_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_06 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LF1RD_0RC0LE_---1RC_0LA0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1RF1LD_0LC0RE_---1LC_0RA0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_07 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RA1LD_0LE0RF_1LF0RE_0LB0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1LA1RD_0RE0LF_1RF0LE_0RB0LC_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RF_0LF0LE_0LG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LF_0RF0RE_0RG1LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RG0LD_1LE0LE_1RF0LD_1RC0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1LG0RD_1RE0RE_1LF0RD_1LC0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_10 : ~halts (TM_from_str "1RB0RA_1RC1RD_0LD---_0LA0RE_1LF1RB_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_0RD---_0RA0LE_1RF1LB_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_11 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RG_0RD0LE_1LA1LF_1RA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LG_0LD0RE_1RA1RF_1LA0RC_0RD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_12 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD0RF_1RE1RA_1LC0LG_---1LG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1LD0LF_1LE1LA_1RC0RG_---1RG_0RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_13 : ~halts (TM_from_str "1RB0RB_0LC1RA_1LE1LD_1RA1LF_---1LD_1LD0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_1RE1RD_1LA1RF_---1RD_1RD0RG_1RB0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_14 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LG0LD_1RE0LB_1RA---_1LC0RA_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LF_1RG0RD_1LE0RB_1LA---_1RC0LA_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_15 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0LA_0LE1LD_1RF0LD_0RG---_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD0RA_0RE1RD_1LF0RD_0LG---_1LF1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_16 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0LE_0LE0LG_1RA0LC_---1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD0RE_0RE0RG_1LA0RC_---1LG_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_17 : ~halts (TM_from_str "1RB0RB_0RC1RA_0LD0LE_1LE0LF_1LF1LD_1LG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_0RD0RE_1RE0RF_1RF1RD_1RG0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_18 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LE0LD_1LE0LA_1RA0LF_1LC0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RE0RD_1RE0RA_1LA0RF_1RC0RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_19 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LG0LD_0LE0LF_1RA---_1RE0LC_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RG0RD_0RE0RF_1LA---_1LE0RC_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_20 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LA0LD_1RE0LE_0RB0LG_0RF1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RA0RD_1LE0RE_0LB0RG_0LF1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1936_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LE1LD_1RA0LC_1RF0LB_0RG---_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RE1RD_1LA0RC_1LF0RB_0LG---_1LE0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_22 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LA0LD_1RE0LD_0RF1RG_1LG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0RA0RD_1LE0RD_0LF1LG_1RG1LD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1936_23 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LF_0RB1LC_1RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RF_0LB1RC_1LC1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1936_24 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA0LD_1LC0LD_1RA1RF_1LA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RA0RD_1RC0RD_1LA1LF_1RA0LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
