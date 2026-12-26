(* CTL7D_1313.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1313) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_00 : ~halts (TM_from_str "1RB1RA_0RC1LF_0RD0RA_1RE---_1LB0LG_1LE0RG_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_0LD0LA_1LE---_1RB0RG_1RE0LG_0RE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_01 : ~halts (TM_from_str "1RB1RA_0RC1LF_1LD1RA_1LE1RF_1LB0LD_0RD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1RD1LA_1RE1LF_1RB0RD_0LD0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1313_02 : ~halts (TM_from_str "1RB1RA_0RC1LF_1RD0RG_1LE1LA_0LB1LE_0LC0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1LD0LG_1RE1RA_0RB1RE_0RC0RF_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1313_03 : ~halts (TM_from_str "1RB1RA_0RC1LF_1RD0RG_1LE1LA_0LB1LE_0LC0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1LD0LG_1RE1RA_0RB1RE_0RC0RF_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1313_04 : ~halts (TM_from_str "1RB1RA_0RC1LF_1RD0RG_1LE1RA_0LB1LE_0LC0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1LD0LG_1RE1LA_0RB1RE_0RC0RF_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1313_05 : ~halts (TM_from_str "1RB1RA_0RC1LF_1RD0RG_1LE1RA_0LB1LE_0LC0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1LD0LG_1RE1LA_0RB1RE_0RC0RF_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_06 : ~halts (TM_from_str "1RB1RA_0RC1LG_1RD0LF_1LE1RD_---1LB_1LC0LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RG_1LD0RF_1RE1LD_---1RB_1RC0RF_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1313_07 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD0LE_1LC1RA_1LF0RG_0RG0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LB_1LD0RE_1RC1LA_1RF0LG_0LG0RF_1RD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_08 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD1RE_1LE0LA_---1LF_1LC0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LB_1LD1LE_1RE0RA_---1RF_1RC0RG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_09 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LC1LD_0RA1LE_---0LF_1LD1LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_1RC1RD_0LA1RE_---0RF_1RD1RG_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_10 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD---_1LE1RG_0RD0LF_0LE0LB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD---_1RE1LG_0LD0RF_0RE0RB_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_11 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RG_1RE0LF_---1RC_0LA1LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD0LG_1LE0RF_---1LC_0RA1RG_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_12 : ~halts (TM_from_str "1RB1RA_0RC1RE_0RD---_1LA1RA_1LF0LF_1LG1LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_0LD---_1RA1LA_1RF0RF_1RG1RF_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_13 : ~halts (TM_from_str "1RB1RA_0RC1RE_0RD---_1LE0RF_0LF0LE_1LG1RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_0LD---_1RE0LF_0RF0RE_1RG1LA_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_14 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD1LC_0LE0LD_1LF0RE_1LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_1RD1RC_0RE0RD_1RF0LE_1RG---_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_15 : ~halts (TM_from_str "1RB1RA_0RC1RF_0LD1RG_0RE0LC_1LD1LF_1LG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_0RD1LG_0LE0RC_1RD1RF_1RG---_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_16 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_17 : ~halts (TM_from_str "1RB1RA_0RC1RG_0LD0LG_1RE0RA_1RF---_1LG1RD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_0RD0RG_1LE0LA_1LF---_1RG1LD_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_18 : ~halts (TM_from_str "1RB1RA_0RC1RG_0RD0LA_1RE0LF_1LF0LE_0RA1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_0LD0RA_1LE0RF_1RF0RE_0LA1RD_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1313_19 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD1LE_0LE1RD_1RF0LC_0RC0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD1RE_0RE1LD_1LF0RC_0LC0LA_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_20 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LF_0LE0RF_1RA1LF_1LC0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD0RF_0RE0LF_1LA1RF_1RC0RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_21 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD1LA_1LE0LE_1RF0LD_0RA0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD1RA_1RE0RE_1LF0RD_0LA0LD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_22 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD1LA_1LE0LE_1RF0LD_0RA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD1RA_1RE0RE_1LF0RD_0LA0LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_23 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD1RE_1RE1LB_1LF0LE_1RA1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD1LE_1LE1RB_1RF0RE_1LA1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1313_24 : ~halts (TM_from_str "1RB1RA_1LB0RC_0RE1LD_1LC0LG_---1RF_0RD1LA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB0LC_0LE1RD_1RC0RG_---1LF_0LD1RA_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
