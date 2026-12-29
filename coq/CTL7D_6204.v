(* CTL7D_6204.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6204) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_00 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LD0LE_0RF0LA_0LF1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LG_1RD0RE_0LF0RA_0RF1LG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_01 : ~halts (TM_from_str "1RB---_0RC1LD_1LA---_0RE0RD_1RF0LF_1LF0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RA---_0LE0LD_1LF0RF_1RF0RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_02 : ~halts (TM_from_str "1RB---_0RC1LE_0LD0RA_1LB0LF_0RD1RC_1LG0LC_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0RD0LA_1RB0RF_0LD1LC_1RG0RC_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_03 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RE_1LE0RF_1LD0LF_0RG0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LE_1RE0LF_1RD0RF_0LG0LB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_04 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1RB_0LE1LE_0RF1RG_0LB1RA_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RD1LB_0RE1RE_0LF1LG_0RB1LA_1LG1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_05 : ~halts (TM_from_str "1RB---_1LC1RC_1LE1LD_1RD0RB_1LF0RD_0LG0RB_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RE1RD_1LD0LB_1RF0LD_0RG0LB_0RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_06 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_1LE0RB_0LD1LF_0LG0LA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LC_1RE0LB_0RD1RF_0RG0RA_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_07 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1RD_1LE0RD_0LF1RG_0LC0LG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RD1LD_1RE0LD_0RF1LG_0RC0RG_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_08 : ~halts (TM_from_str "1RB0LA_1LC0RF_---0LD_0RE1LA_1LD1LF_0RB1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_---0RD_0LE1RA_1RD1RF_0LB1LG_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_09 : ~halts (TM_from_str "1RB0LB_0RC0LE_0RD1RD_0RE1RC_1RF1LG_1LB---_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_0LD1LD_0LE1LC_1LF1RG_1RB---_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_10 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RB0LF_1LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0LB0RF_1RA0RG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_11 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE1RG_0RC0LF_1LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE1LG_0LC0RF_1RA0RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_12 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0RG_1LE0LF_0RC0LF_1LA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD0LG_1RE0RF_0LC0RF_1RA1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_0LF1RF_0RG1LB_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LD1LE_0RF1LF_0LG1RB_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_14 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD0RF_0RE0RB_1RF1LC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD0LF_0LE0LB_1LF1RC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_15 : ~halts (TM_from_str "1RB0LD_1LB0LC_0LD---_1RE1LD_1RF0RG_0RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0RC_0RD---_1LE1RD_1LF0LG_0LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_16 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE1LD_0LB1LF_1RF0RA_0LG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1LE1RD_0RB1RF_1LF0LA_0RG0RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_17 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RE1LD_0LE---_1RF1LB_0RA0RF_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1LE1RD_0RE---_1LF1RB_0LA0LF_1RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_18 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA---_0LD1RA_1LE0RF_1RE0RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA---_0RD1LA_1RE0LF_1LE0LG_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_19 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LC0RA_0RE0LC_1LF---_0LF1RA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RC0LA_0LE0RC_1RF---_0RF1LA_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_20 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LA1RD_0RB0RB_1LF---_0RD1LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_1RA1LD_0LB0LB_1RF---_0LD1RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6204_21 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LC1RD_---0LE_1RF1LA_0RB0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RC1LD_---0RE_1LF1RA_0LB0RG_1RG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_22 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LG1RD_1LA0RC_0LF---_0RF1RC_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_1RG1LD_1RA0LC_0RF---_0LF1LC_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_23 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LF1RD_0RF0RE_0RD0LG_0LC1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1RF1LD_0LF0LE_0LD0RG_0RC1RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6204_24 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RC_0RE0RC_1LE0LF_1LG1LF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LC_0LE0LC_1RE0RF_1RG1RF_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
