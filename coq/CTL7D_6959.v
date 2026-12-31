(* CTL7D_6959.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6959) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_00 : ~halts (TM_from_str "1RB---_0LC1RG_0LF0LD_1RE0LA_1LF0RB_0RG1LD_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_0RF0RD_1LE0RA_1RF0LB_0LG1RD_0LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_01 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RG_1LF0LE_0LA0RB_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1LG_1RF0RE_0RA0LB_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_02 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1LE0LB_0RG1RC_1LF0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1RE0RB_0LG1LC_1RF0LG_1RC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6959_03 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RE_1RE1RF_0LF0RC_1RA1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LE_1LE1LF_0RF0LC_1LA1RG_0RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_04 : ~halts (TM_from_str "1RB---_1RC---_1LD0RG_0RC0LE_0LE1LF_0LA0LF_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1RD0LG_0LC0RE_0RE1RF_0RA0RF_0RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_05 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RA_1RG0LE_1RG0LF_0LD0RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LA_1LG0RE_1LG0RF_0RD0LG_1RF0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_06 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0LG_1RF0LE_1RG0LF_0RG0LC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0RG_1LF0RE_1LG0RF_0LG0RC_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_07 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LE_1LE0RB_1RF1LG_0LA1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RE_1RE0LB_1LF1RG_0RA1RF_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_08 : ~halts (TM_from_str "1RB---_1RC1LD_0RD1LG_0LE1RF_1LB1LA_1LG0LB_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_0LD1RG_0RE1LF_1RB1RA_1RG0RB_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_09 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RG_0RF---_0RD0RG_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA1LG_0LF---_0LD0LG_0LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_10 : ~halts (TM_from_str "1RB0LA_0RC1RF_0RD1LA_1LD1RE_1LC1RC_---1RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0LD1RA_1RD1LE_1RC1LC_---1LG_1LC1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6959_11 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_0LE---_1RF0LC_0RF1RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_0RE---_1LF0RC_0LF1LG_1RC0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6959_12 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE0LG_0RE1RF_1LD0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE0RG_0LE1LF_1RD0RB_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6959_13 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1LE0LC_1RF1LA_1RG0LF_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1RE0RC_1LF1RA_1LG0RF_0LG1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6959_14 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LD0LC_1RE---_0RF1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RD0RC_1LE---_0LF1RA_0LF1LG_1RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_15 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0LD_0RE---_0LF1RE_1RG1LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA0RD_0LE---_0RF1LE_1LG1RA_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6959_16 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_1LB1RE_0RE1RF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_1RB1LE_0LE1LF_1RG0RC_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_17 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RG_0LE1RC_1RF1LE_1RG1RA_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LG_0RE1LC_1LF1RE_1LG1LA_1LD1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_18 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD1RA_0LE0RE_0RG0LB_1LA---_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD1LA_0RE0LE_0LG0RB_1RA---_0LC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_19 : ~halts (TM_from_str "1RB0LB_0LC0RD_0LE1RD_1RC0RA_---1LF_1LA0LG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_0RE1LD_1LC0LA_---1RF_1RA0RG_1RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6959_20 : ~halts (TM_from_str "1RB0LB_0LC1LF_1LE1LD_1LE0RF_1RC1LA_---1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1RE1RD_1RE0LF_1LC1RA_---1LG_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_21 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LC_1LE1LB_1RB0RF_1RG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RC_1RE1RB_1LB0LF_1LG0LA_---0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_22 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RG0RD_1LC1LE_1LF1LB_1LC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0LG0LD_1RC1RE_1RF1RB_1RC0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_23 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD0RC_1LE1RF_1LF0RB_1LD0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0LD0LC_1RE1LF_1RF0LB_1RD0RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6959_24 : ~halts (TM_from_str "1RB0LB_1RC1RF_0RD0LA_0RE---_1LF0RG_0LF0LA_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_0LD0RA_0LE---_1RF0LG_0RF0RA_1LE1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
