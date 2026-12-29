(* CTL7D_6280.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6280) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_00 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RD_1LE0RC_---1LF_1LA1RC_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LD_1RE0LC_---1RF_1RA1LC_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_01 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LC1LA_1LE---_1LF0RG_1RE---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1RC1RA_1RE---_1RF0LG_1LE---_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6280_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LF_0LF0LE_0RB0LD_0RA1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA1RF_0RF0RE_0LB0RD_0LA1RG_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_03 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1RA_1LA0RG_1LF1RG_---1LD_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD1LA_1RA0LG_1RF1LG_---1RD_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6280_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LC1RD_---1RE_1RF1LA_0RB0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RC1LD_---1LE_1LF1RA_0LB0RG_1RG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LG_1LA0RB_0LE1RC_1RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1RG_1RA0LB_0RE1LC_1LG0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RB_0LD1LA_0LE1RA_1LF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LB_0RD1RA_0RE1LA_1RF0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_07 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LD1RC_1RE1LB_1LA1RD_---1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_1RD1LC_1LE1RB_1RA1LD_---1RG_1LF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_08 : ~halts (TM_from_str "1RB0LF_0LC1RE_---1LD_1RE1LC_1LF1RA_0LA0LG_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_---1RD_1LE1RC_1RF1LA_0RA0RG_0LD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6280_09 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RF1LD_1LE1LD_1LA0RB_0RA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_0LF1RD_1RE1RD_1RA0LB_0LA1RG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LA1LA_1RB0RE_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA0RD_1RA1RA_1LB0LE_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE1LD_0LB0RD_1LA1RC_---1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LE1RD_0RB0LD_1RA1LC_---1RG_1LF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_12 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1LE_1LC1RD_0LB1LG_1RF0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD1RE_1RC1LD_0RB1RG_1LF0LA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RB_0LE---_1LA0RC_0LF1RA_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0LB_0RE---_1RA0LC_0RF1LA_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_14 : ~halts (TM_from_str "1RB0LG_0LB1RC_0LD1LF_0RD1RE_1LC1RF_1LA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_0RD1RF_0LD1LE_1RC1LF_1RA0LE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_15 : ~halts (TM_from_str "1RB0LG_0LC1LD_0LA1LA_---0RE_1RB0RF_1RE0LC_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_0RA1RA_---0LE_1LB0LF_1LE0RC_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_16 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD1RB_1LE0RC_0LE1LF_1LA1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_0LD1LB_1RE0LC_0RE1RF_1RA1LC_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6280_17 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LE0RD_0RB1RD_0LA0LF_0RD0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_0RE0LD_0LB1LD_0RA0RF_0LD0RE_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_18 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD1LF_0RD1RE_1LC1RF_1LA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD1RF_0LD1LE_1RC1LF_1RA0LE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6280_19 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RA_1LA0LE_0RB0LD_0RG---_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LA_1RA0RE_0LB0RD_0LG---_0RB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_20 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LE1LD_0LB1LG_1LA0LC_1LC1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RE1RD_0RB1RG_1RA0RC_1RC1LA_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_21 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LG_1LE---_0RC1LF_1LB0LC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RG_1RE---_0LC1RF_1RB0RC_1RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_22 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RA0LD_1LE1LA_1RA0LF_0LC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LA0RD_1RE1RA_1LA0RF_0RC1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_23 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RA0LD_1LE1LA_1RA0LF_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LA0RD_1RE1RA_1LA0RF_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6280_24 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA0RF_0LC0LF_0LG1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LB_1RE0RD_1LA0LF_0RC0RF_0RG1LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
