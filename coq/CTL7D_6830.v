(* CTL7D_6830.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6830) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6830_00 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_1RE---_0LC0RF_0RF0RB_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_1LE---_0RC0LF_0LF0LB_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6830_01 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LE0LD_1RE---_1RF1RB_1LF0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RE0RD_1LE---_1LF1LB_1RF0LB_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6830_02 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LF0LD_0RE---_0LF0RB_1RG0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RF0RD_0LE---_0RF0LB_1LG0LG_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_03 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RC0LD_0LB1RE_0RE1RF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LC0RD_0RB1LE_0LE1LF_1RG0RC_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_04 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LB_---0RE_0RE1RF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LD0RB_---0LE_0LE1LF_1RG0RC_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_05 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LB_1RE0LD_0RE1RF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LD0RB_1LE0RD_0LE1LF_1RG0RC_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_06 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LD_0LB0RE_0RE1RF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LD0RD_0RB0LE_0LE1LF_1RG0RC_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_07 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_0LC---_0RE1RF_1LB0LC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_0RC---_0LE1LF_1RB0RC_1RA1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_08 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_0LC---_0RE1RF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_0RC---_0LE1LF_1RG0RC_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_09 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_0LC---_0RF1LG_0RF0RB_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_0RC---_0LF1RG_0LF0LB_1LD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6830_10 : ~halts (TM_from_str "1RB0LA_1LC1RG_0LE0RD_1RE0RB_1LF1RG_1RC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0RE0LD_1LE0LB_1RF1LG_1LC0RA_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_11 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0LE_1LE0LD_1RF1LA_1RG0RF_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0RE_1RE0RD_1LF1RA_1LG0LF_0RF1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_12 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB0LG_1LG0LE_1RF---_0RF1RC_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB0RG_1RG0RE_1LF---_0LF1LC_1LG1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6830_13 : ~halts (TM_from_str "1RB0LA_1RC0LD_1RD---_1LE1RG_1LB0LF_0LA0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1LD---_1RE1LG_1RB0RF_0RA0LG_1RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_14 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB0LE_1RE0LD_0RF1LA_---0LG_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB0RE_1LE0RD_0LF1RA_---0RG_0LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6830_15 : ~halts (TM_from_str "1RB0LA_1RC1RD_0RD0RG_0RE0LA_1LF1LC_1LE1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0LD0LG_0LE0RA_1RF1RC_1RE1RD_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_16 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0LF_1RF0LE_---0LD_0RF1LA_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0RF_1LF0RE_---0RD_0LF1RA_1RF0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_17 : ~halts (TM_from_str "1RB0LB_0LC0RE_---0LD_1RE1LD_1RA1RF_1LC1LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_---0RD_1LE1RD_1LA1LF_1RC1RG_0LC0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6830_18 : ~halts (TM_from_str "1RB0LB_0LC0RE_---1LD_0LE0LF_1RA0RG_0LA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_---1RD_0RE0RF_1LA0LG_0RA0RF_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_19 : ~halts (TM_from_str "1RB0LB_0LC1LB_0RE1RD_1LA1RC_0RD1RF_---0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_0LE1LD_1RA1LC_0LD1LF_---0LG_1RE1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_20 : ~halts (TM_from_str "1RB0LB_0LC1LF_0LE1LD_1LE0RF_1RC1LA_---1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_0RE1RD_1RE0LF_1LC1RA_---1LG_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6830_21 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1RG_1RE0RB_1LB---_0LB1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD1LG_1LE0LB_1RB---_0RB1RF_0LC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6830_22 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_1RC1RE_0RF---_1RG0LD_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0LD_1LC1LE_0LF---_1LG0RD_1RF0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6830_23 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LE0LD_1LA1RE_0RF---_0RG1RF_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RE0RD_1RA1LE_0LF---_0LG1LF_0RG1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6830_24 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RF0LD_1LA1RE_0RF---_0RG1RF_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1LF0RD_1RA1LE_0LF---_0LG1LF_0RB1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
