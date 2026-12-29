(* CTL7D_6288.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6288) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LG0LD_0LE---_0RE1RF_1LG1RB_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RG0RD_0RE---_0LE1LF_1RG1LB_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_01 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RD1LA_0LG0RE_1RF0LB_1RB1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LD1RA_0RG0LE_1LF0RB_1LB1LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6288_02 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LC1RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_03 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA0RG_0LF0LG_0RC0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA0LG_0RF0RG_0LC0RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_04 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0RG_1LA---_0LF1RA_0LE0RD_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0LG_1RA---_0RF1LA_0RE0LD_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_05 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LA1RD_0RD0RB_1LF0LG_1RG0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1RA1LD_0LD0LB_1RF0RG_1LG0RC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD---_0LD1RA_1LF0RB_0RG0RB_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD---_0RD1LA_1RF0LB_0LG0LB_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_07 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD0RB_0LE---_1LF0RB_1RA0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0LD0LB_0RE---_1RF0LB_1LA0RG_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_08 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RE_1LC1LA_0LE1RF_0RG0RF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LE_1RC1RA_0RE1LF_0LG0LF_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_09 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LD1RD_0LD1RE_1RF---_0RG0RF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1RD1LD_0RD1LE_1LF---_0LG0LF_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_10 : ~halts (TM_from_str "1RB1LF_1LB1LC_0RD1RC_1LE1RC_0LA0RE_0LG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1RC_0LD1LC_1RE1LC_0RA0LE_0RG0RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_11 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1RE_1LD1LE_1LA0RC_0LB0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD1LE_1RD1RE_1RA0LC_0RB0RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_12 : ~halts (TM_from_str "1RB1LG_0RC0LC_0LD0RF_1LE0RF_1RA0LA_0RB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_0RD0LF_1RE0LF_1LA0RA_0LB1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_13 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RD0LC_1LE1LG_---1LF_0RF0RA_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1LD0RC_1RE1RG_---1RF_0LF0LA_1LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_14 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LD_0RE1LE_1LF0LA_1LG0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RD_0LE1RE_1RF0RA_1RG0LB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_15 : ~halts (TM_from_str "1RB1RC_1RC0LF_0RD1RG_0LE1LF_1RF---_1LD1LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_0LD1LG_0RE1RF_1LF---_1RD1RA_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_16 : ~halts (TM_from_str "1RB1RC_1RC0RB_0RD0LF_0RE1LA_1LF0LA_0LG1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LB_0LD0RF_0LE1RA_1RF0RA_0RG1RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6288_17 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RC_1RE0RD_1RG1LF_0LE1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LC_1LE0LD_1LG1RF_0RE1RE_1LA0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_18 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD---_0LE0LF_0LD1RA_0RB1LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD---_0RE0RF_0RD1LA_0LB1RG_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_19 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC1RA_1LE---_0RB0RE_1LG0RE_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC1LA_1RE---_0LB0LE_1RG0LE_1RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_20 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC1RA_1LE---_1LE0LC_0RG0RF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC1LA_1RE---_1RE0RC_0LG0LF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_21 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LF_1RA0RG_1LA1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RF_1LA0LG_1RA1RE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_22 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1RG1RE_1RD1LF_0RB0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1LG1LE_1LD1RF_0LB0LF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_23 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RA0LD_1LE1LF_0RA0RC_---0LG_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LA0RD_1RE1RF_0LA0LC_---0RG_0RG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6288_24 : ~halts (TM_from_str "1RB1RE_1RC1RG_0RD1LC_0LE0RB_1LF---_1RG0LF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_0LD1RC_0RE0LB_1RF---_1LG0RF_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
