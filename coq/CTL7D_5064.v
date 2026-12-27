(* CTL7D_5064.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5064) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_00 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RF1LD_0LE1LG_0LB1RE_0RE1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LF1RD_0RE1RG_0RB1LE_0LE1LC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_01 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RA1RE_1RC0RG_1LB1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LA1LE_1LC0LG_1RB1RB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_02 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RF1LD_0RE0LE_0LB0LD_---0RB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LF1RD_0LE0RE_0RB0RD_---0LB_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_03 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LF0LD_1LE1LG_1LA1LD_0RA---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RF0RD_1RE1RG_1RA1RD_0LA---_0RC1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RA_0LE0LA_0RD1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LA_0RE0RA_0LD1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RA_0LE0LF_1RG1LF_1LE0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LA_0RE0RF_1LG1RF_1RE0LD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_06 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RE0LD_0LC1LB_1RF0LB_0RD---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LE0RD_0RC1RB_1LF0RB_0LD---_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5064_07 : ~halts (TM_from_str "1RB0RC_1LC1LE_1LD0LB_0RE0LA_0LG0RF_---1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1RD0RB_0LE0RA_0RG0LF_---1LA_1RC1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5064_08 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB0LG_0RA1RE_0RC1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB0RG_0LA1LE_0LC1RB_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RC0RD_1LE1RD_1LG1LF_1LA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LC0LD_1RE1LD_1RG1RF_1RA0RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_10 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1LB_1LE1LC_0RF0RG_1LD1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD1RB_1RE1RC_0LF0LG_1RD1LA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_11 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LD1LC_0LE0RA_1RA1LG_1LE0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1RD1RC_0RE0LA_1LA1RG_1RE0LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_12 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE1LD_0LB1LE_0LF0RC_0RA0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LE1RD_0RB1RE_0RF0LC_0LA0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_13 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA1LD_0RE0LF_---0LB_1LD1LB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LA1RD_0LE0RF_---0RB_1RD1RB_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_14 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA1LD_0RE0LF_---0LB_1LD1LD_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LA1RD_0LE0RF_---0RB_1RD1RD_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_15 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0RA0LE_0LC1LF_1LG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1LA_0LA0RE_0RC1RF_1RG0RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_16 : ~halts (TM_from_str "1RB0RC_1RC0RG_1RD1LB_1RE0RE_1LF0LE_1RA1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1LD1RB_1LE0LE_1RF0RE_1LA1RE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_17 : ~halts (TM_from_str "1RB0RD_0LC0RE_0LD1LC_1RA0LD_1LD1RF_1RG1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_0RD1RC_1LA0RD_1RD1LF_1LG1RD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5064_18 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD1LC_1RF0LB_1RA---_0RG0LA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LE_1LD1RC_1LF0RB_1LA---_0LG0RA_1RB0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_19 : ~halts (TM_from_str "1RB0RD_0RC0RA_0LD0LF_1RE0RG_1LC1RB_1LA1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_0RD0RF_1LE0LG_1RC1LB_1RA1RC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_20 : ~halts (TM_from_str "1RB0RD_0RC0RC_0LD1LD_1LE0LB_1RF1LD_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LC_0RD1RD_1RE0RB_1LF1RD_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_21 : ~halts (TM_from_str "1RB0RD_1LB1RC_0LF1LD_0LG1RE_---1RF_1LG0RA_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1LC_0RF1RD_0RG1LE_---1LF_1RG0LA_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_22 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_0RE0RC_1LB0RF_1RG1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA0RB_0LE0LC_1RB0LF_1LG1RB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_23 : ~halts (TM_from_str "1RB0RD_1LC0RD_---1LD_1LE0RE_1LF1LG_0LG1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_---1RD_1RE0LE_1RF1RG_0RG1RF_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5064_24 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF---_1RC1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF---_1LC1LG_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
