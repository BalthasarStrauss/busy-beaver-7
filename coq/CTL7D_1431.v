(* CTL7D_1431.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1431) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_00 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD0RF_1LE0LG_---0LA_1RA1LF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD0LF_1RE0RG_---0RA_1LA1RF_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_01 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD1RF_1LE0LD_1LB1LE_0RG1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD1LF_1RE0RD_1RB1RE_0LG1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_02 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD1RF_1LE0LD_1LB1LE_0RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD1LF_1RE0RD_1RB1RE_0LG1LA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_03 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD1RF_1LE0LD_1LB1LE_0RG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD1LF_1RE0RD_1RB1RE_0LG1LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_04 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD1RF_1LE0LD_1LB1LE_0RG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD1LF_1RE0RD_1RB1RE_0LG1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_05 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD1RF_1LE0LD_1LB1LE_0RG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD1LF_1RE0RD_1RB1RE_0LG1LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_06 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD1RF_1LE0LD_1LB1LE_0RG1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD1LF_1RE0RD_1RB1RE_0LG1LA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_07 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD1RF_1LE0LD_1LB1LE_1RG1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD1LF_1RE0RD_1RB1RE_1LG1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_08 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD1RF_1LE0LD_1LB1LE_1RG1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD1LF_1RE0RD_1RB1RE_1LG1LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_09 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD1RF_1LE0LD_1LB1LE_1RG1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD1LF_1RE0RD_1RB1RE_1LG1LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_10 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD1RF_1LE0LD_1LB1LE_1RG1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD1LF_1RE0RD_1RB1RE_1LG1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_11 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD1LF_1LD0LE_1RF0LE_1RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_0LD1RF_1RD0RE_1LF0RE_1LA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_12 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RA_1LE0LG_1RC1LF_0LD---_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LA_1RE0RG_1LC1RF_0RD---_0LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_13 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD0LB_1LB1RG_0LF1LC_1RC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1LD0RB_1RB1LG_0RF1RC_1LC0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_14 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD0LG_1LB1RC_1RF0LB_0RA---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1LD0RG_1RB1LC_1LF0RB_0LA---_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_15 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD0RA_1LE1RG_1LF0RF_0LA1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1LD0LA_1RE1LG_1RF0LF_0RA1RD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_16 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD1RF_1LB0RE_1LD0LE_1RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1LD1LF_1RB0LE_1RD0RE_1LA1LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_17 : ~halts (TM_from_str "1RB1RC_0RC0LF_0LC1RD_0RE0RF_1LF1RG_1LB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_0RC1LD_0LE0LF_1RF1LG_1RB0RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_18 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD0LE_0LC1LE_1RF1LG_1RB1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1RD0RE_0RC1RE_1LF1RG_1LB1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_19 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD0LE_1LE0LG_1RA0RB_0LB1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1RD0RE_1RE0RG_1LA0LB_0RB1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1431_20 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD0RA_1LE1LC_1RA1RB_0LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1RD0LA_1RE1RC_1LA1LB_0RA0RG_1RF---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_21 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD1RA_1LE0LE_1LB0LA_---1LG_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1RD1LA_1RE0RE_1RB0RA_---1RG_1RE0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_22 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD1RB_1LE1LG_1RA1LD_---0RE_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1RD1LB_1RE1RG_1LA1RD_---0LE_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_23 : ~halts (TM_from_str "1RB1RC_0RC0LF_1RD1RB_1RE1LA_1LB0LE_---1LG_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1LD1LB_1LE1RA_1RB0RE_---1RG_1RD1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1431_24 : ~halts (TM_from_str "1RB1RC_0RC0LG_0LC1RD_1RE0RG_1LF0RF_---1LB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RG_0RC1LD_1LE0LG_1RF0LF_---1RB_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
