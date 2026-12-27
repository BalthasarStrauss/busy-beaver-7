(* CTL7D_6064.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6064) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_00 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1LD_0LE0LC_1RC1LB_---0RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF1RD_0RE0RC_1LC1RB_---0LA_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_01 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LD0RC_0LE0LF_1LF---_1RB0LG_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LA_1RD0LC_0RE0RF_1RF---_1LB0RG_0LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_02 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RB1LE_0LF1LC_0RB---_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RG1RA_0LB1RE_0RF1RC_0LB---_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_03 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RF1LA_0LG1LE_0RB0LB_1RE0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LF1RA_0RG1RE_0LB0RB_1LE0LE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_04 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RG1RA_---1LE_0LF0LE_1LA0RC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LC_1LG1LA_---1RE_0RF0RE_1RA0LC_1LF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_05 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RE0LE_0RA1LF_0RC0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LB_0LE0RE_0LA1RF_0LC0RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_06 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1RG_0LA0LC_1LA0RF_0RG---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA1LG_0RA0RC_1RA0LF_0LG---_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_07 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_0RD1LB_1RB1RF_1RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LE_0LD1RB_1LB1LF_1LC1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6064_08 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD1RA_1LE0LA_0RF0LC_0RB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD1LA_1RE0RA_0LF0RC_0LB0LG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RA_1LE1LG_0RC1LF_0LE1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LA_1RE1RG_0LC1RF_0RE1RE_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1RF1RA_1LE0RF_0LA0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_1LF1LA_1RE0LF_0RA0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LD1RA_1LE0RF_0RG0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RD1LA_1RE0LF_0LG0RF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LG1RA_1LE0RF_---0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RG1LA_1RE0LF_---0LC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6064_13 : ~halts (TM_from_str "1RB0LD_1RC1LD_0LA0LF_---0RE_1LF0RG_1LA0LC_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RD_0RA0RF_---0LE_1RF0LG_1RA0RC_1LE1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_14 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RG_0LA0LC_---0RF_0LB0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1LG_0RA0RC_---0LF_0RB0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_15 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RG_0LA0LC_0RF0RE_1RC---_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1LG_0RA0RC_0LF0LE_1LC---_0LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_16 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA---_0LG1LE_1LC1LF_0RA1LA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA---_0RG1RE_1RC1RF_0LA1RA_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_17 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1LF_1LG1LE_1RC1LD_---0RB_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1RF_1RG1RE_1LC1RD_---0LB_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_18 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1LG_0RA1LE_1LF1LD_1LB1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1RG_0LA1RE_1RF1RD_1RB1RC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_19 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD1LC_1LA0RC_0LF0LA_0RG1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1LD1RC_1RA0LC_0RF0RA_0LG1RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_20 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LF0RD_1RE1RG_1LA1LF_0RD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1RF0LD_1LE1LG_1RA1RF_0LD0LA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_21 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RF_1LF0LB_0RG0LE_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LF_1RF0RB_0LG0RE_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_22 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RF_1LF1LG_0RG0LE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LF_1RF1RG_0LG0RE_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_23 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0RE0RB_1LG1LF_0LA1RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LF_0LE0LB_1RG1RF_0RA1LG_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6064_24 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD0RG_1LE0LB_0RC1LF_1LD1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD0LG_1RE0RB_0LC1RF_1RD1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
