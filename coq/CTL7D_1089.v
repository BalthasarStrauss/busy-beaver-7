(* CTL7D_1089.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1089) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_0RA1RE_0RA1LB_1LB0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_0LA1LE_0LA1RB_1RB0RG_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_01 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LC0LD_1LA1LD_0RC0RD_1RF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RC0RD_1RA1RD_0LC0LD_1LF1LG_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_02 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD1LD_1LE0LC_1RF1LA_---0RG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_0LD1RD_1RE0RC_1LF1RA_---0LG_1RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_03 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF0LD_1RE1LG_1LA0RB_0RE1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LF0RD_1LE1RG_1RA0LB_0LE1LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_04 : ~halts (TM_from_str "1RB0LF_0LC1LC_1RD1LB_1RE0RB_1LF0RC_0LG1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_1LD1RB_1LE0LB_1RF0LC_0RG1RA_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_05 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LA0RB_1LC0RE_1RD1LE_1LC0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_1RA0LB_1RC0LE_1LD1RE_1RC0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_06 : ~halts (TM_from_str "1RB0LF_0LC1LE_0LD1LC_0RA1LG_0RF1RE_0LD0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RE_0RD1RC_0LA1RG_0LF1LE_0RD0RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_07 : ~halts (TM_from_str "1RB0LF_0LC1LE_0LD1LC_1RE---_1RA0RE_---1LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RE_0RD1RC_1LE---_1LA0LE_---1RG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_08 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LE1LD_0RB0RF_---1LA_0LG1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RE1RD_0LB0LF_---1RA_0RG1RF_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_09 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD1RD_1LB0RG_0LF0LB_1RG1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_0LD1LD_1RB0LG_0RF0RB_1LG1RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1LG_1RE0RA_1RF---_1LA0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1RG_1LE0LA_1LF---_1RA0RG_1RD1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1089_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RA_1LE1LF_1RC0LE_1LA1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LA_1RE1RF_1LC0RE_1RA1LG_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1089_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RD_1RE0RF_1LF1RG_1LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LD_1LE0LF_1RF1LG_1RA0RF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1RA_1LE0LD_0LG0LF_1LD0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1LA_1RE0RD_0RG0RF_1RD0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_14 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE1LC_1RC0RE_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE1RC_1LC0LE_1RF1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_15 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD0RA_1LD0LE_0LA1LF_1LE1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1LD0LA_1RD0RE_0RA1RF_1RE1RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_16 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0RA_0LE1RE_0LA1LE_1LE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD0LA_0RE1LE_0RA1RE_1RE0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_17 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LC0RD_1RE0LD_1RA---_0LA1LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1RC0LD_1LE0RD_1LA---_0RA1RG_0RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_18 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RE_1LB1RE_0LA1LE_1RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0LE_1RB1LE_0RA1RE_1LC1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_19 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RG_0LE---_1RA1LF_0LG0LF_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0LG_0RE---_1LA1RF_0RG0RF_0LE1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_20 : ~halts (TM_from_str "1RB0LF_1LB0RC_---1LD_1RE0RF_1RG1LA_1RE0LE_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0LC_---1RD_1LE0LF_1LG1RA_1LE0RE_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_21 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1RD_0RG1RE_1LF0RC_1RA0LA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1LD_0LG1LE_1RF0LC_1LA0RA_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_22 : ~halts (TM_from_str "1RB0LF_1LC0LB_0RE1RD_1LF1RC_1LE1RA_1LG0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_0LE1LD_1RF1LC_1RE1LA_1RG0LF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_23 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RD0LB_1RA0RC_1LF1LB_---0RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1LD0RB_1LA0LC_1RF1RB_---0LG_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1089_24 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RA1LD_0LE0LC_1LF0LA_1RC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0LA1RD_0RE0RC_1RF0RA_1LC0RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
