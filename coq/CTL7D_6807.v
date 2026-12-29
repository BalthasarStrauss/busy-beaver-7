(* CTL7D_6807.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6807) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LF_1RE0LE_1LA1RG_0LA1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0RF_1LE0RE_1RA1LG_0RA1RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_1LF1LE_0RA1RF_1LA0RD_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_1RF1RE_0LA1LF_1RA0LD_1LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6807_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD---_0RE1LD_0RA1RA_1RE1LG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD---_0LE1RD_0LA1LA_1LE1RG_0RD1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6807_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RF_1LE1RD_0LA1LE_1RA1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LF_1RE1LD_0RA1RE_1LA1RB_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_04 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LD0LC_1RE---_1LG1RF_1LA0RE_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1RD0RC_1LE---_1RG1LF_1RA0LE_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_05 : ~halts (TM_from_str "1RB0LG_0LC0LD_---1RD_0RE1RF_1LE1LA_0RD1RD_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RD_---1LD_0LE1LF_1RE1RA_0LD1LD_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_06 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_1LE1RG_1RF1LE_0RG0LF_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LF_1RE1LG_1LF1RE_0LG0RF_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_07 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0LC_1RE---_0RE1RF_1LA0RE_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0RC_1LE---_0LE1LF_1RA0LE_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6807_08 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RF_1RE1LB_---0RF_1RA1RC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA1LF_1LE1RB_---0LF_1LA1LC_1LF0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_09 : ~halts (TM_from_str "1RB0LG_0RC1RB_0LD0LC_0RE1LD_0RF0LA_1LF1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_0RD0RC_0LE1RD_0LF0RA_1RF1RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6807_10 : ~halts (TM_from_str "1RB0LG_0RC1RG_1LD0RA_1RE0LE_0LC1LF_1RC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_1RD0LA_1LE0RE_0RC1RF_1LC0RD_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6807_11 : ~halts (TM_from_str "1RB0LG_1LB0LC_0LD1LA_1RE---_0RE1RF_1LC0LB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_0RD1RA_1LE---_0LE1LF_1RC0RB_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_12 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD1LA_0RE---_0RG1RF_0RF1RE_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD1RA_0LE---_0LG1LF_0LF1LE_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_13 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD0RE_1RF0RD_1LC0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD0LE_1LF0LD_1RC0LB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_14 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE---_0RE1RF_1LE0RG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE---_0LE1LF_1RE0LG_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_15 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE1RF_0RD1LE_0RG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE1LF_0LD1RE_0LG---_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_16 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD---_1LF1RE_1LE0RD_0LA0LF_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD---_1RF1LE_1RE0LD_0RA0RF_1LF1RF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_17 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RC1RD_0RF1LB_1RC1LA_0LA0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0LC1LD_0LF1RB_1LC1RA_0RA0LC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_18 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LB1LD_1RE1LG_1LA0RF_1RC0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1RB1RD_1LE1RG_1RA0LF_1LC0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_19 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LB0LD_1RE0RE_0RE1RF_1RC1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RB0RD_1LE0LE_0LE1LF_1LC1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_20 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LB1LD_1RE1LG_1RC0RE_1LA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RB1RD_1LE1RG_1LC0LE_1RA0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_21 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LF1LD_1RE1LF_1RC0RE_0LA1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RF1RD_1LE1RF_1LC0LE_0RA1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6807_22 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1RD_1LA1RE_0RF---_1RD0LC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1LD_1RA1LE_0LF---_1LD0RC_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6807_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA1RD_0RB1RE_0RD1RC_---1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA1LD_0LB1LE_0LD1LC_---1RD_1RA1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6807_24 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RF_1LF1LE_0LD0LE_0RF0RA_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LF_1RF1RE_0RD0RE_0LF0LA_1LG0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
