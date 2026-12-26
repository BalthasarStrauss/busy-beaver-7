(* CTL7D_1851.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1851) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE1LD_1LC---_1LF1LA_0RA1LG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE1RD_1RC---_1RF1RA_0LA1RG_0LE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE1RD_0LD0RC_0LF1LE_0RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE1LD_0RD0LC_0RF1RE_0LA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE1RD_0RC0RC_0LF1LE_0RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE1LD_0LC0LC_0RF1RE_0LA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE1RD_1LA0RC_0LF1LE_0RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE1LD_1RA0LC_0RF1RE_0LA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LF1LD_1LE---_0LC0LE_0RG1RD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RF1RD_1RE---_0RC0RE_0LG1LD_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1851_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RD0LC_1LE1RD_1LB0RF_0LD0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LD0RC_1RE1LD_1RB0LF_0RD0LA_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0RB0LF_0LF1RD_0LD1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0LB0RF_0RF1LD_0RD1RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_1LB0LD_1RB1RA_0RC---_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_1RB0RD_1LB1LA_0LC---_1LD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE1LD_0LC1LF_1RA0RF_1RE0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE1RD_0RC1RF_1LA0LF_1LE0RB_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LB_1LE0LD_0RF1RA_1LD1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RD0RB_1RE0RD_0LF1LA_1RD1LE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LF0LD_0LE0LC_1RE0RB_1LD1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RF0RD_0RE0RC_1LE0LB_1RD1LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_11 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LF0LD_0RE---_1LC0RA_1LG0LB_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RF0RD_0LE---_1RC0LA_1RG0RB_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LF0LD_0RE0LB_1RA0RB_0LD0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RF0RD_0LE0RB_1LA0LB_0RD0LD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_13 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0RD_---1LE_1LF0RC_1LC0LE_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LA0LD_---1RE_1RF0LC_1RC0RE_0RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_15 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_1LB0LA_0RA0LA_0RA0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LE0RD_1RB0RA_0LA0RA_0LA0LE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_16 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_1LB0LE_0LE0RA_1RB---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LE0RD_1RB0RE_0RE0LA_1LB---_1LD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_17 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_1LE1LC_1RA1RA_1RC0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LE0RD_1RE1RC_1LA1LA_1LC0RD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_18 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RF0LD_1RE0LC_1LD0LE_0RA0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LF0RD_1LE0RC_1RD0RE_0LA0LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_19 : ~halts (TM_from_str "1RB1RF_1LC1LA_---1LD_0LE0LG_0RA0LB_1RG0RA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_---1RD_0RE0RG_0LA0RB_1LG0LA_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_20 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LD0LB_1RD1LE_---1LF_1LB0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_0RD0RB_1LD1RE_---1RF_1RB0LG_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_21 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LD0LC_0LE0LA_1RE1LF_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_0RD0RC_0RE0RA_1LE1RF_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_22 : ~halts (TM_from_str "1RB1RF_1LC1LA_0RD0LB_---0RE_1LF1LA_1LB0RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_0LD0RB_---0LE_1RF1RA_1RB0LG_0LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_23 : ~halts (TM_from_str "1RB1RF_1LC1LA_0RD0LB_---1LE_1RA1LB_1LF0RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_0LD0RB_---1RE_1LA1RB_1RF0LG_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1851_24 : ~halts (TM_from_str "1RB1RF_1LC1LA_0RD0LB_0RE1RD_---1LF_1LB0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_0LD0RB_0LE1LD_---1RF_1RB0LG_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
