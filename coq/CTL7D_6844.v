(* CTL7D_6844.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6844) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6844_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LD_1LE1RB_1RF1RC_---0RB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LD0RD_1RE1LB_1LF1LC_---0LB_1LA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_01 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LE0LD_1LB1RF_1LA0RG_---0RA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1RE0RD_1RB1LF_1RA0LG_---0LA_1LB0RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_02 : ~halts (TM_from_str "1RB0RE_1LC1LF_0LD1LB_1LE---_1RA1RF_0LA0LG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0RD1RB_1RE---_1LA1LF_0RA0RG_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_03 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA0LD_1RC0LB_1RF---_0RC1RG_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA0RD_1LC0RB_1LF---_0LC1LG_1LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_04 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA0LD_1RC0LB_1RF0LG_0RC1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA0RD_1LC0RB_1LF0RG_0LC1LE_---1RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_05 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LA1LA_1LD0RB_0LE1LF_0LG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RA1RA_1RD0LB_0RE1RF_0RG0RF_1LB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_06 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LA1LA_1LD0RB_0LF---_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RA1RA_1RD0LB_0RF---_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_07 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LC1LA_0RD0RB_1LF0LE_0LA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RC1RA_0LD0LB_1RF0RE_0RA0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_08 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LC1LA_0RD0RB_1LF0LE_1LG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RC1RA_0LD0LB_1RF0RE_1RG0RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_09 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LB_0RA0LC_1RF1LE_---1RA_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RB_0LA0RC_1LF1RE_---1LA_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_10 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LC1LD_1RB1RA_---0RF_0RC0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RC1RD_1LB1LA_---0LF_0LC0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_11 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LC1LD_1RG1RA_---0RF_0RC0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RC1RD_1LG1LA_---0LF_0LC0RG_0RF0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_12 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LC1LD_1RB1RA_---0RF_0RC0LG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RC1RD_1LB1LA_---0LF_0LC0RG_1RC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_13 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD0LA_0LE---_0LF1RE_1RG1LB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD0RA_0RE---_0RF1LE_1LG1RB_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6844_14 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD0RF_1LA1LD_0LD0LB_1RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD0LF_1RA1RD_0RD0RB_1LE1LG_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_15 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LC1LD_1RB1RA_---0RF_0RC0LC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RC1RD_1LB1LA_---0LF_0LC0RC_0RD1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6844_16 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0RC_0LG1LB_1RA0LF_1LE0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0LC_0RG1RB_1LA0RF_1RE0RB_---0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_17 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LC1LD_1LG1RA_---0RF_0RC0LC_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RC1RD_1RG1LA_---0LF_0LC0RC_0LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_18 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LC1LD_1RF1RA_---0RF_0RC0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RC1RD_1LF1LA_---0LF_0LC0RG_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_19 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LC1LD_1RG1RA_---0RF_0RC0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RC1RD_1LG1LA_---0LF_0LC0RG_0RF0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_20 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD1RF_1LC1LA_0RG1LB_---0LA_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD1LF_1RC1RA_0LG1RB_---0RA_0LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_21 : ~halts (TM_from_str "1RB0RE_1RC1RF_0RD1RG_1LE---_1LF0LD_0LA1LG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_0LD1LG_1RE---_1RF0RD_0RA1RG_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_22 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RE1LD_1LC0LC_0RG1RF_1LG0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1LE1RD_1RC0RC_0LG1LF_1RG0LD_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_23 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA0RD_1RE1RG_1LF1RD_1LB0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_1LA0LD_1LE1LG_1RF1LD_1RB0RF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6844_24 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA1LD_1LC0LG_0RF1RA_1LB1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RA1RD_1RC0RG_0LF1LA_1RB1LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
