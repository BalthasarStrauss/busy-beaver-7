(* CTL7D_851.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 851) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_00 : ~halts (TM_from_str "1RB0RA_0RC1RC_1LD0LA_1LE1RA_---1RF_0LG0LF_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LC_1RD0RA_1RE1LA_---1LF_0RG0RF_1LG1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_01 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1LB_1LE0LF_1LF---_1RG1LC_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1RB_1RE0RF_1RF---_1LG1RC_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_851_02 : ~halts (TM_from_str "1RB0RA_1LC0LA_1RD0LB_0LA1RE_0RD0RF_0LD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RA_1LD0RB_0RA1LE_0LD0LF_0RD1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_851_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG1LD_0RE1LA_1RA0LF_1LE0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0RG1RD_0LE1RA_1LA0RF_1RE0RB_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD0LD_1RE0LC_1RB0RG_1RA1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1RD0RD_1LE0RC_1LB0LG_1LA1RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE1RF_0LB0LE_1LD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE1LF_0RB0RE_1RD1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_06 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD0RF_1LB0LE_1LG1LC_1RC0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RA_1RD0LF_1RB0RE_1RG1RC_1LC0RD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_07 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RF_0RE0LB_1LC---_1RA0RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1LF_0LE0RB_1RC---_1LA0LG_0LE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_08 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD0RF_1RE1RA_1LC0LG_---1LG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1LD0LF_1LE1LA_1RC0RG_---1RG_0RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_09 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD0LF_0RE0LA_1RF1RG_1LC0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD0RF_0LE0RA_1LF1LG_1RC0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_10 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0RE_0LF0LC_0LB---_1LG0LD_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD0LE_0RF0RC_0RB---_1RG0RD_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_11 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_851_12 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RG_1LE0LE_0LF1LD_1RA1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LG_1RE0RE_0RF1RD_1LA1RD_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_13 : ~halts (TM_from_str "1RB0RB_0LC0RF_---1LD_1RE0LE_1RG1LB_0LD1LF_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LF_---1RD_1LE0RE_1LG1RB_0RD1RF_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_14 : ~halts (TM_from_str "1RB0RB_0LC1RA_1LE1LD_1RA1LF_---1LD_1LD0LG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_1RE1RD_1LA1RF_---1RD_1RD0RG_1RC0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_15 : ~halts (TM_from_str "1RB0RB_0LC1RG_---0RD_1LE1LA_0LF1LE_1RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LG_---0LD_1RE1RA_0RF1RE_1LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_16 : ~halts (TM_from_str "1RB0RB_0RC0RD_1LD0RF_0LE1RE_1RG0RF_1LC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_1RD0LF_0RE1LE_1LG0LF_1RC0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_17 : ~halts (TM_from_str "1RB0RB_0RC0RF_1RD0LD_1RE0LG_1LF1LA_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1LD0RD_1LE0RG_1RF1RA_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_18 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LE_1RE0RG_0LB0LC_1LE1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RE_1LE0LG_0RB0RC_1RE1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_19 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_20 : ~halts (TM_from_str "1RB0RB_1LB0LC_0LD1RF_1RE0LA_0RA---_0RC1RG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0RC_0RD1LF_1LE0RA_0LA---_0LC1LG_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_21 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RF1LD_1RC1LE_1LC1LF_0LG0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1LF1RD_1LC1RE_1RC1RF_0RG0LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_22 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LG1RD_0RC1LE_---0LF_1RD0LD_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_0RG1LD_0LC1RE_---0RF_1LD0RD_1RA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_23 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LE0LD_1LE---_0RA0LB_0RE1RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RE0RD_1RE---_0LA0RB_0LE1LG_0RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_851_24 : ~halts (TM_from_str "1RB0RB_1LC1LC_1LA0LD_1RE0LE_0RF1LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RC_1RA0RD_1LE0RE_0LF1RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
