(* CTL7D_1167.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1167) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1RE_0RB1RE_0RB0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1LE_0LB1LE_0LB0LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_01 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LG_1LA1LD_1RF1RB_---0RA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD0RG_1RA1RD_1LF1LB_---0LA_1RC1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_02 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LF1LD_0LE0LA_1LA1RE_---1RG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RF_1RF1RD_0RE0RA_1RA1LE_---1LG_0LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1167_03 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1LE_0LA1RF_0RG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1RE_0RA1LF_0LG0RB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_04 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LF1LD_0LE0LA_1LA1RE_---0LG_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RF1RD_0RE0RA_1RA1LE_---0RG_0LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_05 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LA0LD_1LA1LA_0RF1RG_1RD0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RA0RD_1RA1RA_0LF1LG_1LD0LC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1167_06 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LF0LD_1LA0RB_1RD1RB_1LG0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RF0RD_1RA0LB_1LD1LB_1RG0LC_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_07 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0RA_0LA0LE_0LF1LE_1RG1RD_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD0LA_0RA0RE_0RF1RE_1LG1LD_0LG1LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_08 : ~halts (TM_from_str "1RB1LC_0RC0LE_1RD0LG_1LB0RA_1LF0LA_---1LG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RE_1LD0RG_1RB0LA_1RF0RA_---1RG_1RC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_09 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD0RE_1LE0RD_0LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_0RD0LE_1RE0LD_0RF0LA_1RA1RG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_10 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LF_0RE0RG_1RF0RC_1LA1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0RF_0LE0LG_1LF0LC_1RA1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RA1LD_0RE0LA_1RG0LC_0RC1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LA1RD_0LE0RA_1LG0RC_0LC1LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_12 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_1RA1LD_0RF0LA_---1LA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_1LA1RD_0LF0RA_---1RA_0LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1167_13 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LE_0RF0RC_0LA1LA_1RA1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RE_0LF0LC_0RA1RA_1LA1RC_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LA_1LE0RG_1LF1LB_1RD---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RA_1RE0LG_1RF1RB_1LD---_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1167_15 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_1RE0RC_1LF1RF_---0RG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_1LE0LC_1RF1LF_---0LG_0RE1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1167_16 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LA_0RC1LE_1LB1RB_0RG0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RA_0LC1RE_1RB1LB_0LG0LE_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_17 : ~halts (TM_from_str "1RB1LC_1LB1RC_1RE0RD_1RE0LE_1RF1LG_1LA0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LC_1LE0LD_1LE0RE_1LF1RG_1RA0RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_18 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_1RB1LG_0LD0RF_1RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_1LB1RG_0RD0LF_1LB1RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_19 : ~halts (TM_from_str "1RB1LC_1LC1LB_1RD1LA_0RG1LE_---0LF_1RD0LD_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_1LD1RA_0LG1RE_---0RF_1LD0RD_0RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_20 : ~halts (TM_from_str "1RB1LC_1LC1LG_1LA1RD_0RC1LE_---0LF_1RD0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_1RA1LD_0LC1RE_---0RF_1LD0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1167_21 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RG1LD_0LE0LE_1RA1LE_1LC0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_0LG1RD_0RE0RE_1LA1RE_1RC0LA_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_22 : ~halts (TM_from_str "1RB1LC_1RC---_0RD0LG_1RE1LE_1RF0LC_1RG1RA_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_0LD0RG_1LE1RE_1LF0RC_1LG1LA_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_23 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RA_0RE0RC_0LF---_1LG1LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1LD0LA_0LE0LC_0RF---_1RG1RF_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1167_24 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RB0RE_0LF0RG_1LB---_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RC_1LB0LE_0RF0LG_1RB---_1LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
