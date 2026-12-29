(* CTL7D_6698.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6698) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_00 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1LD_1RE0LD_1RF1RB_1LG0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_0LA1RD_1LE0RD_1LF1LB_1RG0LG_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1RG0RA_0RB0RD_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1LG0LA_0LB0LD_1LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_02 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RG_1RF0LF_1LE0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LG_1LF0RF_1RE0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_03 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LC_0RE0RB_0RG0LF_1LE0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RC_0LE0LB_0LG0RF_1RE0RF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_04 : ~halts (TM_from_str "1RB---_0RC1RF_0LD1RB_1RC1LE_1LB0LE_0RG0LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD1LB_1LC1RE_1RB0RE_0LG0RD_1RE0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_05 : ~halts (TM_from_str "1RB---_0RC1RG_0LD1RB_1LE0RA_1LB0LF_1LB1LE_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD1LB_1RE0LA_1RB0RF_1RB1RE_0LD0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_06 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LD_1LE1LC_1RF0RC_1LC0RA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RD_1RE1RC_1LF0LC_1RC0LA_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_07 : ~halts (TM_from_str "1RB---_1LC1RD_1RF0LD_0RE0LB_0LB0RD_1RG0RF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LF0RD_0LE0RB_0RB0LD_1LG0LF_0RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6698_08 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA0LB_0RF1LC_1RG0RA_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1RA0RB_0LF1RC_1LG0LA_0RE0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6698_09 : ~halts (TM_from_str "1RB---_1LC1RG_0LC1RD_1LF0RE_1LB0RB_0LA0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RC1LD_1RF0LE_1RB0LB_0RA0RF_0LG0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_10 : ~halts (TM_from_str "1RB---_1RC---_1RD0RE_1LC0LF_1RF0LF_1LE0LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1LD0LE_1RC0RF_1LF0RF_1RE0RG_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_11 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LF_1RA0RE_1RF0LF_1LE0LG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RF_1LA0LE_1LF0RF_1RE0RG_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_12 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RG0LE_1LB1LF_1LB0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LG0RE_1RB1RF_1RB0RE_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_13 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RB_1RC0LE_0RA0LF_1LG0LG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LB_1LC0RE_0LA0RF_1RG0RG_0RD1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_14 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RE_0LE1LG_0RA1LF_0LD---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LE_0RE1RG_0LA1RF_0RD---_0LC1LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6698_15 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD1RE_0LD1LA_0RG0LF_1LA0RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD1LE_0RD1RA_0LG0RF_1RA0LF_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6698_16 : ~halts (TM_from_str "1RB0LB_0LC0RC_1LE1LD_1LA1RG_0RF---_0RG1RF_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LC_1RE1RD_1RA1LG_0LF---_0LG1LF_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_17 : ~halts (TM_from_str "1RB0LB_1LA0LC_0LE0LD_1RE1RG_1RF0LC_0RA1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_0RE0RD_1LE1LG_1LF0RC_0LA1LC_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_18 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_1LC1RE_1RF---_1RG0RG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0LD_1RC1LE_1LF---_1LG0LG_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6698_19 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD0LD_0RE0LC_0RB0LA_1RE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD0RD_0LE0RC_0LB0RA_1LE1LG_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_20 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LA_0LE---_1LA0LF_0RB1LG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0RA_0RE---_1RA0RF_0LB1RG_0LB0LF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_21 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RF_1LE1LD_1RF1LA_---0RG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_0RA0LF_1RE1RD_1LF1RA_---0LG_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_22 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LA0RF_1LE1LD_1RF1LA_---0RA_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_0RA0LF_1RE1RD_1LF1RA_---0LA_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6698_23 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_1RC0LA_1RF---_0RG0RB_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LE_1LC0RA_1LF---_0LG0LB_1LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6698_24 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA0RG_0RF1RE_1RD1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA0LG_0LF1LE_1LD1LA_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
