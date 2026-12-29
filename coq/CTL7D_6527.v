(* CTL7D_6527.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6527) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6527_00 : ~halts (TM_from_str "1RB---_0LC0RG_0RA1RD_1RE0LB_0LF0RG_0RD1LF_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LA1LD_1LE0RB_0RF0LG_0LD1RF_1LC1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1RG0RA_0RB0RD_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1LG0LA_0LB0LD_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_02 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RD_1LE1LD_1RF0LC_1RA1RG_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD1LD_1RE1RD_1LF0RC_1LA1LG_0LE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_03 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RE_1RE0LG_1LF0RA_0LC0LD_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LE_1LE0RG_1RF0LA_0RC0RD_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_04 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RD_0RG0LF_1LE0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LD_0LG0RF_1RE0RF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_05 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1LE0LD_0RF0LD_1LG1RA_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1RE0RD_0LF0RD_1RG1LA_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_06 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1LF_1LE0LB_0RF0LD_1LG1RA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD1RF_1RE0RB_0LF0RD_1RG1LA_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_07 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_0RE0RG_1RF0LF_1LE1LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RG_0LE0LG_1LF0RF_1RE1RD_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_08 : ~halts (TM_from_str "1RB---_0RC1RD_1LC1RB_0RG0LE_1LB1LF_1LB0LF_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RC1LB_0LG0RE_1RB1RF_1RB0RF_1RE0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_09 : ~halts (TM_from_str "1RB---_1LC0RA_1RE0LD_0LB0RG_1RD1LF_0LD1LE_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LE0RD_0RB0LG_1LD1RF_0RD1RE_0LE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_10 : ~halts (TM_from_str "1RB---_1LC1RF_1RC0RD_1RE1LE_0LF1RA_0RG0LB_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LC0LD_1LE1RE_0RF1LA_0LG0RB_0RB0LF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LE_1RE0LE_1LD1LF_0RC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RE_1LE0RE_1RD1RF_0LC0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_12 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_0LE1LC_1LB0RA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_0RE1RC_1RB0LA_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RG0LE_0LE1LF_1LB0LC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LG0RE_0RE1RF_1RB0RC_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_14 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RA1LC_1LB0RA_0RG0LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_0LA1RC_1RB0LA_0LG0RD_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_15 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0RA1LE_0LD0LC_1LC0RA_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0LA1RE_0RD0RC_1RC0LA_0LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6527_16 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RD1LC_1RE1LB_---0RA_0RG1RF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_0LD1RC_1LE1RB_---0LA_0LG1LF_0LA1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_17 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RA_1RE0LF_1LF---_0LG1LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LA_1LE0RF_1RF---_0RG1RF_0LB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_18 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1RC_1RB1LA_0LD0RF_0RG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD1LC_1LB1RA_0RD0LF_0LG0LE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_19 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RC_0RE1RG_1LF1RF_1LA---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LC_0LE1LG_1RF1LF_1RA---_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6527_20 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RD0LB_1RE---_0RF0RE_1LA1RF_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_1LD0RB_1LE---_0LF0LE_1RA1LF_1RC0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_21 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1RG_1RE0LD_0RF0LD_1LF0LA_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD1LG_1LE0RD_0LF0RD_1RF0RA_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_22 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0LB_1RF0RE_---1RD_1RG0RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA0RB_1LF0LE_---1LD_1LG0LA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_23 : ~halts (TM_from_str "1RB0LC_1LC0RF_---0LD_1LE0RF_1RF0LG_0LA0RD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_---0RD_1RE0LF_1LF0RG_0RA0LD_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6527_24 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA1LC_0RA1RE_1RF0RG_---1RB_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA1RC_0LA1LE_1LF0LG_---1LB_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
