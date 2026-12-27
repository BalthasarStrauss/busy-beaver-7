(* CTL7D_3574.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3574) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_00 : ~halts (TM_from_str "1RB0LE_1RC0RE_0RD---_1RE0LF_1LA1RC_0LG0RF_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_0LD---_1LE0RF_1RA1LC_0RG0LF_0RE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_01 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_1RF1LA_1RD0LA_0RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LA_1LF1RA_1LD0RA_0LG1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LD_1LA0RE_1LA0LA_1RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RD_1RA0LE_1RA0RA_1LB1LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_03 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD1RF_0LB1LB_1RC0RC_0RG1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD1LF_0RB1RB_1LC0LC_0LG1LE_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_04 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD0RD_1LB0RF_0LA1LA_0LG0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1LD0LD_1RB0LF_0RA1RA_0RG0RF_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_05 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RF_1LB0RE_1RC0LA_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD0LF_1RB0LE_1LC0RA_1LG1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3574_06 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LC1RD_0RF0RE_1RF1LB_1LA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RC1LD_0LF0LE_1LF1RB_1RA0LG_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_07 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_1LA0LA_1RA0LA_0RD0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_1RA0RA_1LA0RA_0LD0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_08 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RG_1LE0RA_0LF0LA_1RG0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LG_1RE0LA_0RF0RA_1LG0RB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_09 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RG_1LE0RA_0LF0LA_1RG1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LG_1RE0LA_0RF0RA_1LG1RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_10 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD1RG_1LA1RA_1RF1LE_0RB0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD1LG_1RA1LA_1LF1RE_0LB0RC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_11 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RD0RC_0LE0RG_---1LF_1LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LD0LC_0RE0LG_---1RF_1RA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_12 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RE0RD_1RE1LF_0LD0RG_1LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LE0LD_1LE1RF_0RD0LG_1RA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_13 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LD1LC_1RE0LE_1RA1LG_1RE0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_0RD1RC_1LE0RE_1LA1RG_1LE0LF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_14 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LB0LD_1LA1LD_1RA0RC_---0LG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RB0RD_1RA1RD_1LA0LC_---0RG_1LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_15 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LF1RD_1LB1RG_0LG0RC_1LA0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RF1LD_1RB1LG_0RG0LC_1RA0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_16 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LD_1RE0LG_1LF1RG_0RB0LD_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1RD_1LE0RG_1RF1LG_0LB0RD_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_17 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD1RG_1LE1RB_1LF---_1LB1LA_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD1LG_1RE1LB_1RF---_1RB1RA_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_18 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0LA_1LE0RB_1RG1LB_---1RG_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0RA_1RE0LB_1LG1RB_---1LG_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_19 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LE_1RE1RB_0RF0LG_1LD---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RE_1LE1LB_0LF0RG_1RD---_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3574_20 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RD_1RE1RG_1LA1RE_1LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LD_1LE1LG_1RA1LE_1RA0RE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_21 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1LA_1LE1LB_1LA1LE_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_1LD1RA_1RE1RB_1RA1RE_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_22 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RD_0RE1LG_1LF---_1LA0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD0LD_0LE1RG_1RF---_1RA0RA_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_23 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RB_1LE---_0LF0LA_1RD0LA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LB_1RE---_0RF0RA_1LD0RA_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3574_24 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD0LA_1LE0RB_1RB0LD_1LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD0RA_1RE0LB_1LB0RD_1RG0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
