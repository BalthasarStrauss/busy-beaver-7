(* CTL7D_1579.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1579) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_0LE0LD_1LB0LA_0RA---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_0RE0RD_1RB0RA_0LA---_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_0LE0LD_1LB0LA_0RA---_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_0RE0RD_1RB0RA_0LA---_0LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_0LE0LD_1LB0LA_0RA---_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_0RE0RD_1RB0RA_0LA---_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1LF_1LA1RE_1LC1RF_0LC0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD1RF_1RA1LE_1RC1LF_0RC0LD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD---_1LE0LD_1RF0LF_0RC1LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1LD---_1RE0RD_1LF0RF_0LC1RG_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_05 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD---_1RE0LB_1LF1RC_1LA0LF_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1LD---_1LE0RB_1RF1LC_1RA0RF_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD0LF_0RE1LF_1LE1RA_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1LD0RF_0LE1RF_1RE1LA_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD0LF_1LE1RB_1LG1LC_0LA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1LD0RF_1RE1LB_1RG1RC_0RA0RC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1579_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD1LA_1LE1RA_0RC0LF_0LD0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1LD1RA_1RE1LA_0LC0RF_0RD0RE_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_09 : ~halts (TM_from_str "1RB1RD_1RC1LA_0RD0RG_1LE0RF_1LF0LD_0RB0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RA_0LD0LG_1RE0LF_1RF0RD_0LB0RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_10 : ~halts (TM_from_str "1RB1RD_1RC1LA_1LD0RD_1RF1LE_1RF0LB_---0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RA_1RD0LD_1LF1RE_1LF0RB_---0LG_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_11 : ~halts (TM_from_str "1RB1RD_1RC1LA_1LD1RA_1RE0LD_1RF---_1LG0RB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RA_1RD1LA_1LE0RD_1LF---_1RG0LB_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_12 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LC1LA_0RG1LE_---0LF_1RD0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_0RC1RA_0LG1RE_---0RF_1LD0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_13 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD0RG_1LD0LE_1LA0LF_0RB0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_0LD0LG_1RD0RE_1RA0RF_0LB0LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_1RD0LC_1LE1RF_1RG0LB_0RE0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1LD0RC_1RE1LF_1LG0RB_0LE0LB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_15 : ~halts (TM_from_str "1RB1RD_1RC1LB_1RD0RG_0RE0LB_0RF0LF_1LD---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1LD0LG_0LE0RB_0LF0RF_1RD---_1RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_16 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LA0LC_1LE1RG_1RF0LE_0LD---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_0RA0RC_1RE1LG_1LF0RE_0RD---_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_17 : ~halts (TM_from_str "1RB1RD_1RC1LC_0RD0LB_1LE0LA_0LF1LG_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_0LD0RB_1RE0RA_0RF1RG_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_18 : ~halts (TM_from_str "1RB1RD_1RC1LC_0RD0LB_1LE0LA_0LF1LG_1RB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_0LD0RB_1RE0RA_0RF1RG_1LB0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_19 : ~halts (TM_from_str "1RB1RD_1RC1LC_1LD1LD_1RF0LE_0RA0LB_1RA1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_1RD1RD_1LF0RE_0LA0RB_1LA1LG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_20 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0RA_0RC0LE_0LF1LB_0LG0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA0LA_0LC0RE_0RF1RB_0RG0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_21 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0RA_0RC0LE_0LF1LB_0LG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA0LA_0LC0RE_0RF1RB_0RG0RB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_22 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0RA_0RC0LE_0LF1LB_1LG0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA0LA_0LC0RE_0RF1RB_1RG0RB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_23 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0RA_0RC0LE_0LF1LB_1LG0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA0LA_0LC0RE_0RF1RB_1RG0RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1579_24 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0RA_1RF0LE_0RF1LB_0LG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA0LA_1LF0RE_0LF1RB_0RG0RC_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
