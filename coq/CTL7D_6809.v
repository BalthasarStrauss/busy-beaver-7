(* CTL7D_6809.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6809) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6809_00 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LG_1RA0RE_1LG1LF_0LC---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RG_1LA0LE_1RG1RF_0RC---_0LE1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6809_01 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0RA_0LE---_1LB1LF_0RG1LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_0LD0LA_0RE---_1RB1RF_0LG1RG_1RF1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_02 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD1LB_1RB0LE_1RF0LC_1RG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD1RB_1LB0RE_1LF0RC_1LG---_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_03 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0LG_1LE1LD_1RF0LC_0LA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LC_1RD0RG_1RE1RD_1LF0RC_0RA1LF_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_04 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0LG_1LE1LD_1RF0LC_0LA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LC_1RD0RG_1RE1RD_1LF0RC_0RA1LF_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_05 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LA1LD_1LA1LF_1LG1RA_---1LE_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LE_0RA1RD_1RA1RF_1RG1LA_---1RE_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6809_06 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LC1LD_1RE1LA_0RB1RE_0LG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RF_1RC1RD_1LE1RA_0LB1LE_0RG---_1LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_07 : ~halts (TM_from_str "1RB0RB_1LB0LC_1LD1RB_1RE1LA_---1RF_1RG1RD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0RC_1RD1LB_1LE1RA_---1LF_1LG1LD_0LA0LF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_08 : ~halts (TM_from_str "1RB0RB_1LB1LC_1RD1RC_1LG0RE_---0RF_0RG0LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1RC_1LD1LC_1RG0LE_---0LF_0LG0RG_1RD1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_09 : ~halts (TM_from_str "1RB0RB_1LC---_1LE0LD_1LC1LC_0RF1LD_0RG1RF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_1RE0RD_1RC1RC_0LF1RD_0LG1LF_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6809_10 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LG1LD_1RA0LE_1RA1LF_0LC---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0RG1RD_1LA0RE_1LA1RF_0RC---_0RA1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_11 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD0RA_0LE1LE_1RC0LF_0LG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD0LA_0RE1RE_1LC0RF_0RG0RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_12 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD0RA_0LE1LE_1RC0LF_1LG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD0LA_0RE1RE_1LC0RF_1RG0RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RA0LD_1LE1RG_0RA0LE_1LD---_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LA0RD_1RE1LG_0LA0RE_1RD---_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_14 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD1LA_1LE1RF_1RA0LD_0LE---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1LD1RA_1RE1LF_1LA0RD_0RE---_1LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6809_15 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_---0LE_1LE0LF_1LG0LC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_---0RE_1RE0RF_1RG0RC_1LB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6809_16 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_---0LE_1RA0LF_1LG0LC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_---0RE_1LA0RF_1RG0RC_1LB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6809_17 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1LE_0LE0LC_1RF0RD_1RA1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1RE_0RE0RC_1LF0LD_1LA1LE_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6809_18 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LC_0RE1RF_1LE0LC_0RG0LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RC_0LE1LF_1RE0RC_0LG0RF_1LA1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6809_19 : ~halts (TM_from_str "1RB0RC_0LA0RF_1RD1RA_1LE0RA_0LF0LD_1RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1LD1LA_1RE0LA_0RF0RD_1LA1LG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_20 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RD1LB_1LE0LF_0RB0LD_0LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LD1RB_1RE0RF_0LB0RD_0RE0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6809_21 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RE0LD_1RC0RF_1LC0RA_1LB1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LE0RD_1LC0LF_1RC0LA_1RB1LE_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_22 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD0LD_1LA0RG_0RF0RG_1RA1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD0RD_1RA0LG_0LF0LG_1LA1RD_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_23 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LB1RC_1RD1LE_0LA0LF_0LG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RD_1RB1LC_1LD1RE_0RA0RF_0RG0RA_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6809_24 : ~halts (TM_from_str "1RB0RC_0RC0RF_0RD0RG_0RE0LE_1LE1LA_0LA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_0LD0LG_0LE0RE_1RE1RA_0RA1RA_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
