(* CTL7D_6487.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6487) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6487_00 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD1LA_0RB0LE_0LF0LD_0RC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD1RA_0LB0RE_0RF0RD_0LC1RG_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_01 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_0RE---_1LF0LA_1LG1RG_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_0LE---_1RF0RA_1RG1LG_1RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6487_02 : ~halts (TM_from_str "1RB1RC_0LC1RF_1RA1LD_0RE1LB_1LC0LE_---0RG_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LF_1LA1RD_0LE1RB_1RC0RE_---0LG_1RB1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_03 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1LG_0RF1LE_0RA1LD_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1RG_0LF1RE_0LA1RD_1RA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_04 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1LG_0RG1LF_0LE1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1RG_0LG1RF_0RE1RF_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_05 : ~halts (TM_from_str "1RB1RC_0RC1LD_1RD0RA_1LE0LB_0RA0LF_1LG---_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RD_1LD0LA_1RE0RB_0LA0RF_1RG---_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_06 : ~halts (TM_from_str "1RB1RC_0RC1RE_1RD0RA_1LB1LG_---0LF_1LB1LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1LD0LA_1RB1RG_---0RF_1RB1RF_1RA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_07 : ~halts (TM_from_str "1RB1RC_1LA---_0RE0LD_0LG1LC_1LD1RF_1RA0RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0LE0RD_0RG1RC_1RD1LF_1LA0LG_1LE0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_08 : ~halts (TM_from_str "1RB1RC_1LC1LA_0LG0RD_1LF0LE_1LD1LB_1RA1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RA_0RG0LD_1RF0RE_1RD1RB_1LA1RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6487_09 : ~halts (TM_from_str "1RB1RC_1LC1RB_1LD0RA_0LE0LB_1LF0LG_1RC1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_1RD0LA_0RE0RB_1RF0RG_1LC1RF_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6487_10 : ~halts (TM_from_str "1RB1RC_1LC1RB_1LD0RA_0LE0LB_1RF0LF_0LG---_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_1RD0LA_0RE0RB_1LF0RF_0RG---_1LC1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_11 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE0LA_0RF0RE_0RB0LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE0RA_0LF0LE_0LB0RG_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_12 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_1LD0LC_0RF0RE_1RG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_1RD0RC_0LF0LE_1LG0RD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_13 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LC1RA_1LD1LB_---0RF_0RG0RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_0RC1LA_1RD1RB_---0LF_0LG0LF_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_14 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RB0RE_0LA0RF_0RG0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LB0LE_0RA0LF_0LG0RF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_15 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RF1RE_0RG1LF_0RB0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LF1LE_0LG1RF_0LB0LF_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_16 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0RD_1RF0LE_1LD1LB_---1RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA0LD_1LF0RE_1RD1RB_---1LG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_17 : ~halts (TM_from_str "1RB1RE_0LC1RF_0LE1LD_1LC0LF_1RA0RG_0RA1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LF_0RE1RD_1RC0RF_1LA0LG_0LA1LB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_18 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_1LE0LC_0RF0RD_0LF1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LB0RD_1RE0RC_0LF0LD_0RF1LG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_19 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RD0RD_1LA1RC_1LG1LF_0LA0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LD0LD_1RA1LC_1RG1RF_0RA0RE_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_20 : ~halts (TM_from_str "1RB1RF_0LC0LA_---1LD_1LE0LC_1RA0LG_1LB1RE_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RA_---1RD_1RE0RC_1LA0RG_1RB1LE_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6487_21 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_0LG0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_0RG0LD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6487_22 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RF_0LE0LG_0RA1LE_1RC1RF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LF_0RE0RG_0LA1RE_1LC1LF_0LC0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6487_23 : ~halts (TM_from_str "1RB1RF_0RC1LG_1RD---_1LE0LD_1RA0LD_0RA0LB_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_1LD---_1RE0RD_1LA0RD_0LA0RB_0LG0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6487_24 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD---_1LE0LD_0RB1LF_1LD0RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD---_1RE0RD_0LB1RF_1RD0LA_1RE1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
