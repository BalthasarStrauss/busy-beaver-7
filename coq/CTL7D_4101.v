(* CTL7D_4101.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4101) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_00 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_0RC0RB_0LF0LG_0LD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_0LC0LB_0RF0RG_0RD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LD0LC_1RA0LD_1RE1RF_1RG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RD0RC_1LA0RD_1LE1LF_1LG0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_03 : ~halts (TM_from_str "1RB1LE_1LC1RE_0LD0LC_1RD1LB_---1LF_1LC1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_0RD0RC_1LD1RB_---1RF_1RC1LG_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_04 : ~halts (TM_from_str "1RB1LE_1LC1RF_0RA0LD_1LC1RC_1LF1LA_0RG0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_0LA0RD_1RC1LC_1RF1RA_0LG0RE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_05 : ~halts (TM_from_str "1RB1LE_1LC1RG_0RD1RC_0LE---_0RF0LF_1LG0LA_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_0LD1LC_0RE---_0LF0RF_1RG0RA_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_06 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RA_0LE0LD_1RF1LC_0RE1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LA_0RE0RD_1LF1RC_0LE1LG_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_07 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD0LE_1RF0RA_0LC0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1RD0RE_1LF0LA_0RC0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_08 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0LE_1RF0RA_0LC0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0RE_1LF0LA_0RC0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_09 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD---_1RB0LE_1RG1LF_1RF1LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD---_1LB0RE_1LG1RF_1LF1RA_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_10 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RF_---1LA_0LB1LG_0LA1RF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_0RD0LF_---1RA_0RB1RG_0RA1LF_0RD0LB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4101_11 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD1RF_1RC0LA_0LD0RF_---1RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD1LF_1LC0RA_0RD0LF_---1LG_1RA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_12 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD1RG_1RG1LA_0RF0LD_---1RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0RD1LG_1LG1RA_0LF0RD_---1LE_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_13 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RB_1RC1LA_1LD0LG_0RC1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LB_1LC1RA_1RD0RG_0LC1LB_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_14 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RF_1RG0LA_0LB0LD_0RE0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LF_1LG0RA_0RB0RD_0LE0LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_15 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_1LC---_0RF1LF_0LG0RB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_1RC---_0LF1RF_0RG0LB_1RB0LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_16 : ~halts (TM_from_str "1RB1LF_0LC1RC_1RE1RD_1LD0RB_1LA---_1RC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LC_1LE1LD_1RD0LB_1RA---_1LC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_17 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RA0LD_1LE0LB_1LA1RA_1RG1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_0LA0RD_1RE0RB_1RA1LA_1LG1RD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4101_18 : ~halts (TM_from_str "1RB1LF_0LC1RF_1RA1LD_1LE0LC_1LC1RE_1RE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_1LA1RD_1RE0RC_1RC1LE_1LE1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_19 : ~halts (TM_from_str "1RB1LF_0LC1RG_1RB1LD_1LE1LC_1RA0LE_1RD1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_1LB1RD_1RE1RC_1LA0RE_1LD1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_20 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD0LG_1LA1RB_0LA1LE_1LD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD0RG_1RA1LB_0RA1RE_1RD0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_21 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1RA_1LB---_1LA1LG_1LG0LA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD1LA_1RB---_1RA1RG_1RG0RA_0RA1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_22 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD1RE_1LA1RD_1LD0RG_1LD0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD1LE_1RA1LD_1RD0LG_1RD0RA_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4101_23 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD0RF_0RE1RD_1LE1RA_0LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD0LF_0LE1LD_1RE1LA_0RA0RF_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4101_24 : ~halts (TM_from_str "1RB1LF_0RC1RE_0LD0RG_0RE---_1LF1RB_0LA0LF_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_0RD0LG_0LE---_1RF1LB_0RA0RF_1RD1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
