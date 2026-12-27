(* CTL7D_5237.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5237) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_00 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RC1LD_0RE0LG_---1RF_1LE1RA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0LC1RD_0LE0RG_---1LF_1RE1LA_1RB1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_01 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0RA1RE_0LC1LF_1LG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1LA_0LA1LE_0RC1RF_1RG0RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_02 : ~halts (TM_from_str "1RB0RD_0LC1LA_0LE1RD_1RE0LB_0RF1LC_1RG---_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RA_0RE1LD_1LE0RB_0LF1RC_1LG---_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_03 : ~halts (TM_from_str "1RB0RD_1LC0LC_1LD1LB_1RE1LF_1RG1RA_0LF0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_1RD1RB_1LE1RF_1LG1LA_0RF0LC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_04 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RF1LD_1LE0LB_0RB1RB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LF1RD_1RE0RB_0LB1LB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_05 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD0LC_0LE0RF_0RG0LB_1LA---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LD0RC_0RE0LF_0LG0RB_1RA---_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_06 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE1LD_1LC0LB_---1RF_0RA1RE_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LE1RD_1RC0RB_---1LF_0LA1LE_0LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_07 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RF1LD_0RE0LB_0LB1LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1LF1RD_0LE0RB_0RB1RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_08 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE1LD_1LC0LB_---1RF_0RA1RE_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LE1RD_1RC0RB_---1LF_0LA1LE_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_09 : ~halts (TM_from_str "1RB0RD_1LC1LC_1LE1LD_1LC0LB_0RF0LG_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1RE1RD_1RC0RB_0LF0RG_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_10 : ~halts (TM_from_str "1RB0RE_0LC1LD_1RF1LD_0LE0LB_1LB0LG_0RF0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RD_1LF1RD_0RE0RB_1RB0RG_0LF0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_11 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LA1LD_1LE1LB_1RF1LB_---0RG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1RA1RD_1RE1RB_1LF1RB_---0LG_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_12 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0RF_1LE0LC_1RA0LD_1RC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD0LF_1RE0RC_1LA0RD_1LC1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_13 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RF_1LE0LC_1RA0LD_1RC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0LF_1RE0RC_1LA0RD_1LC1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5237_14 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LE0LB_0LF0LD_1RG1LF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RE0RB_0RF0RD_1LG1RF_1LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_15 : ~halts (TM_from_str "1RB0RE_1LC0LA_0RA0LD_1LB0LD_1RD1LF_1RF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_0LA0RD_1RB0RD_1LD1RF_1LF1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_16 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LD1LB_1RA0LD_1RF1LE_---1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RD1RB_1LA0RD_1LF1RE_---1LG_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_17 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RG0LD_1RE0LD_0LF---_0RG0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LG0RD_1LE0RD_0RF---_0LG0RB_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5237_18 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD0LB_1LE0LC_1RF0RF_1RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD0RB_1RE0RC_1LF0LF_1LG0LA_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_19 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RB1LD_1RA0LF_0RG1RF_1RD0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LB1RD_1LA0RF_0LG1LF_1LD0RD_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_20 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF0LD_1RA---_1LC0RA_1LF1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF0RD_1LA---_1RC0LA_1RF1RG_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_21 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_1LE0LF_1RC0LG_0RA1RG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---1RD_1RE0RF_1LC0RG_0LA1LG_0RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_22 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE1LD_0RE1LC_1RF0LB_0RA1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE1RD_0LE1RC_1LF0RB_0LA1LF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_23 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LB_0RA0LC_1RF1RG_1RD1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RD0RB_0LA0RC_1LF1LG_1LD1RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5237_24 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RC1LB_---0RA_1LG0RF_0LF1LC_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1LC1RB_---0LA_1RG0LF_0RF1RC_0RE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
