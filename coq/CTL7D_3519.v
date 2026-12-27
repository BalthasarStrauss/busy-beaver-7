(* CTL7D_3519.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3519) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_00 : ~halts (TM_from_str "1RB1RC_1LA1LB_---1RD_1LE1RA_1LF0LE_0LG0LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RB_---1LD_1RE1LA_1RF0RE_0RG0RF_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_01 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_0LG1LE_1LF0LC_0LA0LG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_0RG1RE_1RF0RC_0RA0RG_0RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_02 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RE1LD_1LB0LA_1RF1RA_1LF0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_0LE1RD_1RB0RA_1LF1LA_1RF0LG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_03 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LA1LD_1LC0LC_1RB0RF_1RG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RA1RD_1RC0RC_1LB0LF_1LG0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RF0LD_1RE0LE_0RB1LG_0LD1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LF0RD_1LE0RE_0LB1RG_0RD1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3519_05 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LD0LC_1RE0LB_0RF0RD_1LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1RD0RC_1LE0RB_0LF0LD_1RA1LG_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3519_06 : ~halts (TM_from_str "1RB1RC_1LC1RC_1RD0LC_0LE0RF_0RA1LD_1RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1LD0RC_0RE0LF_0LA1RD_1LE1LG_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_07 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LF0LD_1RE0LG_0RB1LC_---0LA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RF0RD_1LE0RG_0LB1RC_---0RA_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_08 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RA0LE_0RC0LD_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LA0RE_0LC0RD_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_09 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RA0LE_0RC0LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LA0RE_0LC0RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_10 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RC_1LA1LE_---1LF_0LG0LD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LC_1RA1RE_---1RF_0RG0RD_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_11 : ~halts (TM_from_str "1RB1RD_1LC---_1LC0RA_1LE1RC_0LF1LF_0RG0LE_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RC0LA_1RE1LC_0RF1RF_0LG0RE_0RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LG0RD_1RA1LE_0LF0LB_1LD1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RG0LD_1LA1RE_0RF0RB_1RD1LB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RB1LB_0RC0LE_1LF0LE_1LG1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LB1RB_0LC0RE_1RF0RE_1RG1RA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_14 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RF0RD_0RA1LE_0LF1RC_1LB0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LF0LD_0LA1RE_0RF1LC_1RB0RA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_15 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_0RE0LA_---1RF_1RG1RE_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_0LE0RA_---1LF_1LG1LE_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_16 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_1RE0RE_---1RF_1RG0LA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_1LE0LE_---1LF_1LG0RA_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_17 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RA1RE_0RA1RF_0RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LA1LE_0LA1LF_0LG1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_18 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RG0RD_1LG1RE_1LB1RA_1LB0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1LG0LD_1RG1LE_1RB1LA_1RB0RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3519_19 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RG1LD_1RE0LC_---1RB_1RA0RB_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1LG1RD_1LE0RC_---1LB_1LA0LB_0LG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_20 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LD0RA_0LG1LB_1LF1RC_1LA1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_0RD0LA_0RG1RB_1RF1LC_1RA1RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_21 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA1RB_1LE1LF_0RG0LD_1LD0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_0RA1LB_1RE1RF_0LG0RD_1RD0RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_22 : ~halts (TM_from_str "1RB1RD_1RC0RD_0RD---_1LE0LF_1RA0RF_1RE0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_0LD---_1RE0RF_1LA0LF_1LE0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_23 : ~halts (TM_from_str "1RB1RD_1RC0RD_0RD0LC_1LE1RG_1LF---_1RA1LC_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_0LD0RC_1RE1LG_1RF---_1LA1RC_1LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3519_24 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_---0LE_1LB1LE_0LG1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_---0RE_1RB1RE_0RG1RB_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
