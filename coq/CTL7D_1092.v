(* CTL7D_1092.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1092) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_00 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0RA_1RF1LE_0LA0LD_1LD1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_0RD0LA_1LF1RE_0RA0RD_1RD1LF_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1092_01 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD1LC_0LE1RE_---0RF_1LG1RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD1RC_0RE1LE_---0LF_1RG1LA_1RA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_02 : ~halts (TM_from_str "1RB0LG_1RC0RD_0RD1RA_1LE0LA_0LF1LE_1RC0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_0LD1LA_1RE0RA_0RF1RE_1LC0RE_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_03 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RD_0RF1LE_0RB0LB_1LF0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LD_0LF1RE_0LB0RB_1RF0RA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_04 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0LA_1RE0LC_1RF0RD_1RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1RC_1RD0RA_1LE0RC_1LF0LD_1LC0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_05 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF0LD_1LE0RG_1LC---_1RA1RD_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF0RD_1RE0LG_1RC---_1LA1LD_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_06 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LC---_1RA1LB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RC---_1LA1RB_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_07 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA0RF_0LG0LE_---1LF_1LG1RC_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA0LF_0RG0RE_---1RF_1RG1LC_1RB1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1092_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE1LG_0LC1RC_1LG1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE1RG_0RC1LC_1RG1RA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_09 : ~halts (TM_from_str "1RB0RA_1LC0RC_1LD0LD_1RE0LC_0RF0RG_1RA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1RD0RD_1LE0RC_0LF0LG_1LA0RD_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_10 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LC0LE_0LF1LG_0LD1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0RD_1RC0RE_0RF1RG_0RD1LF_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_11 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD0LB_1LE0LG_0LF1LB_1RA0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1RD0RB_1RE0RG_0RF1RB_1LA0RB_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_12 : ~halts (TM_from_str "1RB0RA_1LC1LD_0LA0RB_1RE0LE_0RG1LF_---0LD_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_0RA0LB_1LE0RE_0LG1RF_---0RD_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_13 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1LG_0RF1LE_0LC0LB_1LA0RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1RD1RG_0LF1RE_0RC0RB_1RA0LG_1RC1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_14 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD1RF_1LE0LE_0LF0LD_0RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD1LF_1RE0RE_0RF0RD_0LA1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_15 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RG_1LE0LE_0LA0LD_1RD0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_0LD0LG_1RE0RE_0RA0RD_1LD0LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_16 : ~halts (TM_from_str "1RB0RB_0LC0RC_1RE1LD_1LB0LD_1RF---_1RA0RG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LC_1LE1RD_1RB0RD_1LF---_1LA0LG_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_17 : ~halts (TM_from_str "1RB0RB_0RC1RD_1RD0LD_1RE0LG_1LF1LA_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LD_1LD0RD_1LE0RG_1RF1RA_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_18 : ~halts (TM_from_str "1RB0RB_1LA0LC_0RD0RG_1LE---_1LF0LF_1RA0LE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA0RC_0LD0LG_1RE---_1RF0RF_1LA0RE_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_19 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0LA_1RE0LE_0RF1LG_1LA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0RA_1LE0RE_0LF1RG_1RA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_20 : ~halts (TM_from_str "1RB0RB_1LC0LA_0LA0LD_1RE0LE_0RF1LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RA_0RA0RD_1LE0RE_0LF1RG_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_21 : ~halts (TM_from_str "1RB0RB_1LC0LF_1RE0LD_0LC0LG_1RA0RC_---1RC_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1LE0RD_0RC0RG_1LA0LC_---1LC_1LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_22 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RG1RD_1LE1LB_1LA0LF_0LD1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LG1LD_1RE1RB_1RA0RF_0RD1RB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_23 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF1LD_1RE0LC_---0RA_0LA1LG_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RF1RD_1LE0RC_---0LA_0RA1RG_1LG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1092_24 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF1LD_1RE0LC_0RG0RA_0LA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RF1RD_1LE0RC_0LG0LA_0RA1RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
