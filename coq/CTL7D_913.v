(* CTL7D_913.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 913) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_00 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF1RD_1LE0LG_1LA0LC_1LD0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RF1LD_1RE0RG_1RA0RC_1RD0RE_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_01 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD0RA_1LE1LG_0LF1LE_1RA---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RD_0RD0LA_1RE1RG_0RF1RE_1LA---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_02 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD1LE_1LE1LB_1RA1LC_1LD1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_0RD1RE_1RE1RB_1LA1RC_1RD1RG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_03 : ~halts (TM_from_str "1RB0RA_0RC1RE_1LD1LF_0LE---_1RA1RB_1LG0LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LE_1RD1RF_0RE---_1LA1LB_1RG0RG_0RE1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_04 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RD1LB_0LC1RE_1RG1RF_0RD1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RC_1LD1RB_0RC1LE_1LG1LF_0LD1LF_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_05 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LD0LB_1RA1RE_0LB0RF_1RG0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA1LE_0RB0LF_1LG0LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_06 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RE1RA_0RC1LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1RE1RD_0RB---_1LE1LA_0LC1RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_07 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LC_1RE0LE_1LF1LB_1LG1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RD0RC_1LE0RE_1RF1RB_1RG1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_913_08 : ~halts (TM_from_str "1RB0RA_1LC1LB_0LB1LD_1LE0LB_1RF0LF_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RB_0RB1RD_1RE0RB_1LF0RF_---0LG_1LA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_09 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LG1RD_0RC1LE_---0LF_1RD0LD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1RG1LD_0LC1RE_---0RF_1LD0RD_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RG0LD_1LA1LE_0LB0LF_1LD0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LG0RD_1RA1RE_0RB0RF_1RD0RC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA1LD_1RE1LD_1LB0LF_---1LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA1RD_1LE1RD_1RB0RF_---1RG_1RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_0RE0RB_0LF1RF_1LG---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_0LE0LB_0RF1LF_1RG---_0RB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE1RF_0LB0LE_1RG0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE1LF_0RB0RE_1LG0LB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_14 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LC1LG_0RA0RC_0RC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RE0RD_1RC1RG_0LA0LC_0LC0RE_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_15 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE0LD_0LB1LG_1RA1RD_0RD---_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1LE0RD_0RB1RG_1LA1LD_0LD---_0LG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_16 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0LC_1RA0LC_1RA1RF_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD0RC_1LA0RC_1LA1LF_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_17 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1RE_0LF0LC_1LD---_1LG0LD_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD1LE_0RF0RC_1RD---_1RG0RD_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_18 : ~halts (TM_from_str "1RB0RB_0LC0RD_---1LD_0LE1LD_1RF0LF_1RG1LB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LD_---1RD_0RE1RD_1LF0RF_1LG1RB_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_19 : ~halts (TM_from_str "1RB0RB_0LC0RF_0RA1LD_0LE0LG_1RF0LB_1RA---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LF_0LA1RD_0RE0RG_1LF0RB_1LA---_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_20 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RD1LD_1RE0LG_1RA0LB_1LE0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LF_1LD1RD_1LE0RG_1LA0RB_1RE0LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_21 : ~halts (TM_from_str "1RB0RB_1LC1LB_0RE1LD_1LA0LD_0RA1RF_---1RG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_0LE1RD_1RA0RD_0LA1LF_---1LG_0RD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_22 : ~halts (TM_from_str "1RB0RB_1LC1LD_1RE1LA_0LA0LB_---1RF_1RC0RG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_1LE1RA_0RA0RB_---1LF_1LC0LG_0LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_23 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LA1RD_0RG1LA_0LF---_1RD0LD_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RA1LD_0LG1RA_0RF---_1LD0RD_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_913_24 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LA0LD_1RE0LE_0RB0LF_0RG0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RA0RD_1LE0RE_0LB0RF_0LG0LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
