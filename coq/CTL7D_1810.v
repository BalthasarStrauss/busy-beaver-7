(* CTL7D_1810.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1810) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_00 : ~halts (TM_from_str "1RB0LE_0LC1RF_---0RD_1LE1RB_1LA0LB_1LC0RG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_---0LD_1RE1LB_1RA0RB_1RC0LG_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0RE1LG_1LF0LD_1RC1LF_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LF_0LE1RG_1RF0RD_1LC1RF_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_02 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_0RE0RB_1LF1LG_0LA0RA_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LF_0LE0LB_1RF1RG_0RA0LA_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1LA_1LA1LE_1LF1LG_0LC0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD1RA_1RA1RE_1RF1RG_0RC0RC_1RF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RE_1LE1RB_1LA0LF_0LG---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LE_1RE1LB_1RA0RF_0RG---_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_1LE0LE_1RB0LD_1RG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LF_1RE0RE_1LB0RD_1LG1RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_1LE0LE_1RB0LD_---1RG_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_1RE0RE_1LB0RD_---1LG_1LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1810_07 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1LG_1RE0RA_0LF1LD_1LC1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1RG_1LE0LA_0RF1RD_1RC1RE_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1810_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RF_1RC0RG_1LA1RF_0LA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LF_1LC0LG_1RA1LF_0RA0RF_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1810_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RG_0LA1RA_1LA0RC_1RB---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0LG_0RA1LA_1RA0LC_1LB---_1LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LD_1LA0RB_1LC1LF_1RB1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RD_1RA0LB_1RC1RF_1LB1RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RA_1LA0LC_0LF---_1LC1LE_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LA_1RA0RC_0RF---_1RC1RE_0LF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_12 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RG_1LA0RE_1RF0LA_1RB0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LG_1RA0LE_1LF0RA_1LB0RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_13 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RE_1LA1RE_0RD1LG_0LA1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LE_1RA1LE_0LD1RG_0RA1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_15 : ~halts (TM_from_str "1RB0LE_0RC1LG_0LD0RB_1LE---_1RF1LC_1LB1RF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_0RD0LB_1RE---_1LF1RC_1RB1LF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_16 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RB_0LE---_1RF1LC_1LG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LB_0RE---_1LF1RC_1RG---_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_17 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RB_0LE---_1RF1LC_1LG1LF_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LB_0RE---_1LF1RC_1RG1RF_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1810_18 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RA_1LA1RE_1LD1LF_---1LG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LA_1RA1LE_1RD1RF_---1RG_0LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_19 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD0RA_1LE0LF_1LG1LA_---1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD0LA_1RE0RF_1RG1RA_---1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_20 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD---_1LD1LE_1RF1LE_0RA0LA_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0LD---_1RD1RE_1LF1RE_0LA0RA_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_21 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_0LG---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_0RG---_1LB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_22 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RD1RC_1LA1RF_1LA0LA_0RG---_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LD1LC_1RA1LF_1RA0RA_0LG---_1RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_23 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RD0LB_1RE0RC_0RF1RC_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LD0RB_1LE0LC_0LF1LC_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1810_24 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RF1LD_1RE---_1LA0RF_0LG1RE_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LF1RD_1LE---_1RA0LF_0RG1LE_1LF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
