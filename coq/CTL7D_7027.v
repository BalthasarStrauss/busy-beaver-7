(* CTL7D_7027.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7027) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_00 : ~halts (TM_from_str "1RB0LC_1LA0LD_1RD---_1RE1LG_0LF0RF_1LF0RD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1LD---_1LE1RG_0RF0LF_1RF0LD_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_01 : ~halts (TM_from_str "1RB0LC_1LA1LD_0RD0LA_1RE1RF_1RB1RC_1RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0LD0RA_1LE1LF_1LB1LC_1LG0LB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_02 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LE1LA_1RF1RC_---0LD_1RB0RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RE1RA_1LF1LC_---0RD_1LB0LG_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_03 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_0RE1RC_0LB0RF_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_0LE1LC_0RB0LF_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7027_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LC1LD_1LE1LF_1RA1LC_1RG0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RC1RD_1RE1RF_1LA1RC_1LG0LD_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_05 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RF_0RC1LE_0LA0LE_0LG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LF_0LC1RE_0RA0RE_0RG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD0RG_1LE---_1LB1LF_0RG1LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1LD0LG_1RE---_1RB1RF_0LG1RB_0LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_07 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1LC1LE_0RA0RG_0LG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1RC1RE_0LA0LG_0RG1LF_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LG_1RE---_1LF1LE_1LA1RF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RG_1LE---_1RF1RE_1RA1LF_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_09 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LC_1RE1LG_1LF1RE_---0RG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD1RC_1LE1RG_1RF1LE_---0LG_0RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7027_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_0RD1RC_1LF---_0RA0LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_0LD1LC_1RF---_0LA0RG_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_11 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---1RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---1LG_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_12 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LD1LC_0RE0RB_1RB0RG_1RA0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LF_0RD1RC_0LE0LB_1LB0LG_1LA0LD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_13 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1LE0RG_0RC1LA_0LA---_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1RE0LG_0LC1RA_0RA---_0LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_14 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RD1RE_0RF0LA_1RG0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_0LF0RA_1LG0RD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7027_15 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LG1LD_1LE0RD_1LA1LB_---0LC_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RG1RD_1RE0LD_1RA1RB_---0RC_0LB1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_16 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA1LD_1RB---_1LE0RB_0LF1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA1RD_1LB---_1RE0LB_0RF1RG_0RD0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_17 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LC1LD_1RB0RA_0RE0RB_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RC1RD_1LB0LA_0LE0LB_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_18 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RE_0LE0RG_0LA1LE_---1LB_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LE_0RE0LG_0RA1RE_---1RB_1RD0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7027_19 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD1RF_1LA1RB_---1RA_0LA0RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD1LF_1RA1LB_---1LA_0RA0LG_1LD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7027_20 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1LB_1LE1RG_1LF---_1RE0LA_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1RB_1RE1LG_1RF---_1LE0RA_0LA0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7027_21 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1RG_1LE1RG_1LF---_1RE0LA_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1LG_1RE1LG_1RF---_1LE0RA_0LA0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_22 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD0RA_1LE1LF_1RC1LC_1LD---_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_0RD0LA_1RE1RF_1LC1RC_1RD---_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7027_23 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_0RF---_0LA0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_0LF---_0RA0RD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7027_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LA1LD_1LE0LD_1LA---_1LF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RA1RD_1RE0RD_1RA---_1RF0LB_0RG1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
