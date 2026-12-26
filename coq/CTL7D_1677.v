(* CTL7D_1677.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1677) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_00 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RG1LD_0LE1LB_0RF0LC_1RA0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1LG1RD_0RE1RB_0LF0RC_1LA0LB_---1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1677_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LD0LC_0RE0LB_1RF---_0RA0RG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RD0RC_0LE0RB_1LF---_0LA0LG_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1677_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LD0LC_0RE0LB_1RF---_0RA0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RD0RC_0LE0RB_1LF---_0LA0LG_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_03 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LD1RD_1RA1LD_0RG0LF_1RD0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RD1LD_1LA1RD_0LG0RF_1LD0LB_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_04 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA0LD_1LE1LC_0LC0RG_1RC1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA0RD_1RE1RC_0RC0LG_1LC1LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_1LB1LA_1RG1RB_0LF0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA1RD_1RB1RA_1LG1LB_0RF0RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_06 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_1LB1LA_1RG1RF_0LF0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA1RD_1RB1RA_1LG1LF_0RF0RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_07 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LA0LD_1LE---_1RB1LG_0RE0RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RA0RD_1RE---_1LB1RG_0LE0LA_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LA0LD_1LE---_1RB1LG_0RE0RE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RA0RD_1RE---_1LB1RG_0LE0LE_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_09 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LC_0LE0LG_0RF1LE_1RA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0RC_0RE0RG_0LF1RE_1LA0LC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LD_0LE0LC_1RE0LB_0RB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0RD_0RE0RC_1LE0RB_0LB1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LD_0LE0LC_1RE0RB_0RB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0RD_0RE0RC_1LE0LB_0LB1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_12 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1LA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1RA1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0RD_1RA1LB_1RG0RF_1RD0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0LD_1LA1RB_1LG0LF_1LD0RF_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_15 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1LC_1RA1LB_1RG0RF_1RD0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1RC_1LA1RB_1LG0LF_1LD0RF_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_16 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LE0LG_1RB0LC_0RA---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LA0RD_1RE0RG_1LB0RC_0LA---_0RD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_17 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RC1RD_1LA0LE_0LB1LD_0LF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LC1LD_1RA0RE_0RB1RD_0RF1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_18 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RC1RD_1LA0LE_0LB1LD_0RB1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LC1LD_1RA0RE_0RB1RD_0LB1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_19 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RC1RD_1LA0LE_0LB1LD_0RB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LC1LD_1RA0RE_0RB1RD_0LB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_20 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD0LD_1RE0LC_1LD0RF_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD0RD_1LE0RC_1RD0LF_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_21 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE0LD_1LB1RG_---0LF_0RG0LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LE0RD_1RB1LG_---0RF_0LG0RF_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_22 : ~halts (TM_from_str "1RB1RE_1LC1RG_---0RD_0LD1LE_0LF0LC_1RA1LF_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_---0LD_0RD1RE_0RF0RC_1LA1RF_0LE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_23 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD0LB_0RE1RA_1LF1RD_1LD0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RD0RB_0LE1LA_1RF1LD_1RD0RF_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1677_24 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD0LC_1LE1LD_1RF0LB_0RG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RD0RC_1RE1RD_1LF0RB_0LG0RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
