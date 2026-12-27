(* CTL7D_5859.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5859) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_00 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RE_0LA0RB_0LF1RF_0RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LE_0RA0LB_0RF1LF_0LD0RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_01 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD1LF_1RE---_1LF0RA_0LC0LG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1LD1RF_1LE---_1RF0LA_0RC0RG_0RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5859_02 : ~halts (TM_from_str "1RB1RE_1LC0LC_0RA0LD_0LB1LB_0LE0RF_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_0LA0RD_0RB1RB_0RE0LF_0LG---_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_03 : ~halts (TM_from_str "1RB1RE_1LC0LC_0RD1LB_0RA1RD_1RF0LD_---1RG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_0LD1RB_0LA1LD_1LF0RD_---1LG_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_04 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RC0RD_---0RE_1LF1RE_1LG1LB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LC0LD_---0LE_1RF1LE_1RG1RB_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD0LC_1LB0RE_1RG1RF_1RB1LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD0RC_1RB0LE_1LG1LF_1LB1RF_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_1LA0LF_1RG1LD_0LC0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LE0RD_1RA0RF_1LG1RD_0RC0LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_07 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD1LC_0LE0LD_0RF1RG_0RG---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1RD1RC_0RE0RD_0LF1LG_0LG---_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_08 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA1LD_1LB1LC_1RA0RB_0LG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA1RD_1RB1RC_1LA0LB_0RG0RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5859_09 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LD0LC_0RE1LA_0RA1RF_0RG---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_0RD0RC_0LE1RA_0LA1LF_0LG---_1RC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_10 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RD_1LF0RE_1RA0RC_1LG0RE_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LD_1RF0LE_1LA0LC_1RG0LE_0RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_11 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LC_0RE0LC_1RF0RE_0RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0RC_0LE0RC_1LF0LE_0LA1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_12 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LC_0RE0LC_1RF0RE_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0RC_0LE0RC_1LF0LE_0LA1LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5859_13 : ~halts (TM_from_str "1RB1RF_0LB0RC_1RD---_1LE1RA_0RA0LF_0LE0LG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_1LD---_1RE1LA_0LA0RF_0RE0RG_1RA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_14 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LG1LD_1LE---_0LF0RB_0RB0LD_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1RG1RD_1RE---_0RF0LB_0LB0RD_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_15 : ~halts (TM_from_str "1RB1RF_1LC0LD_0LD0LB_1RE0LG_0RA0RC_0RE---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_0RD0RB_1LE0RG_0LA0LC_0LE---_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_16 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RB1LD_1LG0RF_1RA0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RB_1LB1RD_1RG0LF_1LA0RD_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_17 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LC0LD_0LE1RF_1RA1RG_0RB0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RC0RD_0RE1LF_1LA1LG_0LB0LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_18 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RC0LD_0RE1LG_1RA0LC_1LD---_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LC0RD_0LE1RG_1LA0RC_1RD---_0RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_19 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RF1LD_0LE0LD_0RB1RA_---0RA_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LF1RD_0RE0RD_0LB1LA_---0LA_1LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_20 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1LG1RE_0RA0RC_0RD---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1RG1LE_0LA0LC_0LD---_1LG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_21 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LF0LD_0RE0LB_1RA0LE_0RB0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RF0RD_0LE0RB_1LA0RE_0LB0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5859_22 : ~halts (TM_from_str "1RB1RF_1RC0LF_0RD0RG_1LE1RA_0RA0LB_1RD0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_0LD0LG_1RE1LA_0LA0RB_1LD0RE_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_23 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD---_0RB0LE_1RF1LD_1LG1RA_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_0RD---_0LB0RE_1LF1RD_1RG1LA_0RB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5859_24 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LD_0RG0LE_0LD0LF_0RD1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0RD_0LG0RE_0RD0RF_0LD1LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
