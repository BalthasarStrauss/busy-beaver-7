(* CTL7D_1716.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1716) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_00 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0LE_1LE0LD_1RF1LA_1LE0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0RD0RE_1RE0RD_1LF1RA_1RE0LG_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1716_01 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1LF_1RA1RE_0RG0RC_1RD0LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD1RF_1LA1LE_0LG0LC_1LD0RA_1RA1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_02 : ~halts (TM_from_str "1RB1LC_1LA0LA_1RD1RE_1RA0RC_1RB0LF_---1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RA_1LD1LE_1LA0LC_1LB0RF_---1RG_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_03 : ~halts (TM_from_str "1RB1LC_1LA0LB_1RD1LG_1RF1RE_1LA0RC_1LB---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RB_1LD1RG_1LF1LE_1RA0LC_1RB---_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_04 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LE_1RA1RE_0LA0RF_1RG---_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RE_1LA1LE_0RA0LF_1LG---_0LE0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LF_0RB1LE_1RB1RF_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RF_0LB1RE_1LB1LF_1LG0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LC_0RE0LD_0LB1RE_1RB1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RC_0LE0RD_0RB1LE_1LB1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LF_1LE---_1LA0LC_0RG1LA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RF_1RE---_1RA0RC_0LG1RA_0RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_08 : ~halts (TM_from_str "1RB1LC_1LA1LA_1RD0LE_1RE0RC_1LC0LF_1LG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RA_1LD0RE_1LE0LC_1RC0RF_1RG0LE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LA_0LE0LD_1RE0RF_1RG1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RA_0RE0RD_1LE0LF_1LG1RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_10 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LF0RE_1RF1RB_---1RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_1RF0LE_1LF1LB_---1LG_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_11 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LE_1LE0RA_0LF0LA_0RA---_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD1RE_1RE0LA_0RF0RA_0LA---_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_12 : ~halts (TM_from_str "1RB1LC_1LC0LA_1RD1LA_0RG0RE_1RF1RB_0RC1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_1LD1RA_0LG0LE_1LF1LB_0LC1LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_13 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LF0LD_0RA1LA_1LD1RE_---1RG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RF0RD_0LA1RA_1RD1LE_---1LG_1LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_14 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LA1LD_1RE0LG_---0RA_0LC0RD_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RA1RD_1LE0RG_---0LA_0RC0LD_1LF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_15 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LE0LD_0LC1LD_0RF0LA_1RA1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_0RE0RD_0RC1RD_0LF0RA_1LA1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_16 : ~halts (TM_from_str "1RB1LC_1LC1LB_0LE0LD_1LA1RD_1RE0RF_1LD0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0RE0RD_1RA1LD_1LE0LF_1RD0LG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_17 : ~halts (TM_from_str "1RB1LC_1LC1LG_1RC0RD_1RE1LD_---1RF_1LB0RA_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_1LC0LD_1LE1RD_---1LF_1RB0LA_0RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_18 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0LD_1RE1LF_1LD0RD_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_0RD0RD_1LE1RF_1RD0LD_1LG1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_19 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LF0LD_1RE0LE_0RB0LG_1RA0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RF0RD_1LE0RE_0LB0RG_1LA0LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_20 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RG_1LE0RF_1LF0LE_0LA1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0LG_1RE0LF_1RF0RE_0RA1RF_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_21 : ~halts (TM_from_str "1RB1LC_1RC0RD_1RD1LF_1RE0LD_0LF0RC_1LG1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1LD1RF_1LE0RD_0RF0LC_1RG1RA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1716_22 : ~halts (TM_from_str "1RB1LC_1RC1LA_1LB0LD_0LA0RE_0RF---_1RD1RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RA_1RB0RD_0RA0LE_0LF---_1LD1LG_1LC0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_23 : ~halts (TM_from_str "1RB1LC_1RC1LE_1RD0RE_0LE1RA_1RG1LF_0LA1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1LD0LE_0RE1LA_1LG1RF_0RA1RB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1716_24 : ~halts (TM_from_str "1RB1LC_1RC1LE_1RD1RF_1RE0RF_0RF0LE_1LG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1LD1LF_1LE0LF_0LF0RE_1RG1LA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
