(* CTL7D_4415.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4415) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4415_00 : ~halts (TM_from_str "1RB1LC_1LA0LA_1LD0LC_0RE1RF_1RE0LD_0RF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RA_1RD0RC_0LE1LF_1LE0RD_0LF1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4415_01 : ~halts (TM_from_str "1RB1LC_1LB1LA_0RD0LD_1LG1RE_0RF0RE_1LD0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1RA_0LD0RD_1RG1LE_0LF0LE_1RD0RB_1LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4415_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RF_0RE0LE_0LC0LB_0RG0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LF_0LE0RE_0RC0RB_0LG0LB_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4415_03 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0LF_1LA1LD_0LF---_1LF0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD0RF_1RA1RD_0RF---_1RF0RG_0RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4415_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0LE_0LC1LB_---1LF_1RA0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD0RE_0RC1RB_---1RF_1LA0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4415_05 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LC0LD_1LA0LA_1RF1RB_0RB0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RC0RD_1RA0RA_1LF1LB_0LB0LG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4415_06 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RC_1LE1RD_1LA0LA_---1LG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LC_1RE1LD_1RA0RA_---1RG_1LB1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4415_07 : ~halts (TM_from_str "1RB1RA_0RC0LE_0LD0RG_1LE---_0LA1LF_0LB1LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_0RD0LG_1RE---_0RA1RF_0RB1RE_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4415_08 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LD0LC_1LA---_0RE0RF_1LG0LA_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RD0RC_1RA---_0LE0LF_1RG0RA_1RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4415_09 : ~halts (TM_from_str "1RB1RB_1LC0RA_0RF0LD_1LE0LG_1RF0LB_1LD1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_0LF0RD_1RE0RG_1LF0RB_1RD1LE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4415_10 : ~halts (TM_from_str "1RB1RE_0LC1RF_1LD0LB_1RA0LE_0LE1LB_0RF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LF_1RD0RB_1LA0RE_0RE1RB_0LF0LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4415_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_1LE0LF_0RB0LD_0RG1RB_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_1RE0RF_0LB0RD_0LG1LB_0RA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4415_12 : ~halts (TM_from_str "1RB1RG_0RC1LF_1RD1RC_1LE0LB_---1LB_0LA0LD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_1LD1LC_1RE0RB_---1RB_0RA0RD_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
