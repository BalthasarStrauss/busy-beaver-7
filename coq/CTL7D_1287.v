(* CTL7D_1287.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1287) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_00 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LF1LD_1LE1LC_1LC0RF_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RF1RD_1RE1RC_1RC0LF_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_01 : ~halts (TM_from_str "1RB1LG_1LC0LE_0RD1LD_1LB1LE_0LF0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0LD1RD_1RB1RE_0RF0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_02 : ~halts (TM_from_str "1RB1LG_1LC0LE_0RF0LD_1LA1RG_1LD1LB_1RB0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0LF0RD_1RA1LG_1RD1RB_1LB0LD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_03 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LA1LD_1LB1LE_0LF0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1RA1RD_1RB1RE_0RF0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_04 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LA1LD_1LB1LE_0LF0RF_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1RA1RD_1RB1RE_0RF0LF_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1287_05 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RD0LB_1RE0RD_0RF0LF_0LA0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1LD0RB_1LE0LD_0LF0RF_0RA0LC_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_06 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RD1LC_1LE0RC_0RB1LF_1LG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1LD1RC_1RE0LC_0LB1RF_1RG1LA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_07 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RE0LD_1LB1LB_1RF0RC_1RB0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1LE0RD_1RB1RB_1LF0LC_1LB0RA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_08 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RE1LD_1LC1LE_0LF0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1LE1RD_1RC1RE_0RF0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_09 : ~halts (TM_from_str "1RB1LG_1LC0LF_---0LD_1LE1LA_1RF1LB_0RA1RF_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_---0RD_1RE1RA_1LF1RB_0LA1LF_1LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1287_10 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LD0LC_1RE0LB_1LB---_0RA0RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RD0RC_1LE0RB_1RB---_0LA0LG_1LF0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_11 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE1LD_1LB1LF_1RA0LA_0LE0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE1RD_1RB1RF_1LA0RA_0RE0LE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_12 : ~halts (TM_from_str "1RB1LG_1LC0LF_0RD0LC_1LB1RE_0RA0LB_0LG---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0LD0RC_1RB1LE_0LA0RB_0RG---_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_13 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LA1LD_1RE0LC_1RF0RF_0LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1RA1RD_1LE0RC_1LF0LF_0RA1LE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_14 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LD0LC_1RE0LB_0RF0RD_0LA0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1RD0RC_1LE0RB_0LF0LD_0RA0LA_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_15 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LD0LD_0LE0RB_1RA0LA_1RB0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1RD0RD_0RE0LB_1LA0RA_1LB0LE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_16 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LE0LD_0LC0LB_0RF---_1RE1RA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1RE0RD_0RC0RB_0LF---_1LE1LA_0LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_17 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LF0LD_0LE0RB_1RA0LA_1RA0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1RF0RD_0RE0LB_1LA0RA_1LA0LE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_18 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD0LB_0RE0RC_1RF0RA_1LB0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1LD0RB_0LE0LC_1LF0LA_1RB0RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_19 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD0LB_1RE0RC_1RB1LA_1LD1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1LD0RB_1LE0LC_1LB1RA_1RD1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_20 : ~halts (TM_from_str "1RB1LG_1LC0LG_---1RD_1LF1RE_0RD0RF_1RA0LB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RG_---1LD_1RF1LE_0LD0LF_1LA0RB_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_21 : ~halts (TM_from_str "1RB1LG_1LC0RA_---0LD_1LE1LA_1RF1LB_0RA1RF_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_---0RD_1RE1RA_1LF1RB_0LA1LF_1LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1287_22 : ~halts (TM_from_str "1RB1LG_1LC0RA_---0LD_1RE0LB_1RF1RF_1LA1RD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_---0RD_1LE0RB_1LF1LF_1RA1LD_0RF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_23 : ~halts (TM_from_str "1RB1LG_1LC0RA_---0LD_1RE1LD_0RF1RE_1LA1RF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_---0RD_1LE1RD_0LF1LE_1RA1LF_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1287_24 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RD0LD_1LE1RE_0LF0RC_1LA1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0LD0RD_1RE1LE_0RF0LC_1RA1RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
