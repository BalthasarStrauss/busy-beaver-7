(* CTL7D_1581.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1581) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_00 : ~halts (TM_from_str "1RB1RD_1RC1RA_1RD0RB_1LE1RE_1RF0LA_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1LD0LB_1RE1LE_1LF0RA_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_01 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA0LG_0LF1LE_---0RA_1LG1LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RA0RG_0RF1RE_---0LA_1RG1RF_0LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_02 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD---_1LE0RA_0LG0LF_0LE0RC_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RD---_1RE0LA_0RG0RF_0RE0LC_1LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1581_03 : ~halts (TM_from_str "1RB1RD_1RC1RC_0RD---_1RE0RE_1LF0LG_0LF0LE_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LC_0LD---_1LE0LE_1RF0RG_0RF0RE_1RA1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_04 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LA0LG_1LE1LD_1RF0LC_1LB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LC_1RA0RG_1RE1RD_1LF0RC_1RB1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_05 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LE1LC_0LA1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RE1RC_0RA1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_06 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_07 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_08 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_09 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_10 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_11 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_12 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LE1LC_0LA1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RE1RC_0RA1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_13 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LF1LC_0LA1RF_0LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RF1RC_0RA1LF_0RA1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_14 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LG1LC_0LE1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RG1RC_0RE1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_15 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LG1LC_0RG1RF_0LA---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RG1RC_0LG1LF_0RA---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_16 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LG1LC_0RG1RF_0LG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RG1RC_0LG1LF_0RG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_17 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LG1LC_0RG1RF_0RA---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RG1RC_0LG1LF_0LA---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_18 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LG1LC_0RG1RF_0RB---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RG1RC_0LG1LF_0LB---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_19 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_0LG1LC_0RG1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0RD_0RG1RC_0LG1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_20 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0RG_0LC1LD_0RF0RB_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0LG_0RC1RD_0LF0LB_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_21 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0RG_0LC1LD_1RF0RB_---1RB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA0LG_0RC1RD_1LF0LB_---1LB_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1581_22 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LD0RA_1LB0LE_1RF0LD_0RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RD0LA_1RB0RE_1LF0RD_0LG---_1RC0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_23 : ~halts (TM_from_str "1RB1RD_1RC1RE_1RD0LG_0LB0RF_1LF---_1RA1LC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1LD0RG_0RB0LF_1RF---_1LA1RC_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1581_24 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LA---_1LE0RA_1LG0LD_1LD0RE_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_0RA---_1RE0LA_1RG0RD_1RD0LE_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
