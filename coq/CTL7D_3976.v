(* CTL7D_3976.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3976) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_00 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1LF_0RA0LC_1RC0RG_0LD0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RD1RF_0LA0RC_1LC0LG_0RD0LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_01 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LD_0RE0LG_1LF1RD_0LA0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_1LD0RD_0LE0RG_1RF1LD_0RA0LC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_02 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1LD1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1RD1LA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_03 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RE1LD_0LC0RF_0RA1LD_---1RG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LE1RD_0RC0LF_0LA1RD_---1LG_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3976_04 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RA1RD_1LF0LB_1RF1LG_1LD0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_0LA1LD_1RF0RB_1LF1RG_1RD0LC_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_05 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD1LB_1RE0LC_0RF0LE_0RA1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1RD1RB_1LE0RC_0LF0RE_0LA1LD_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3976_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE0RD_1RF0LB_1LD0RG_1LB0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RE0LD_1LF0RB_1RD0LG_1RB0LD_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF0LD_1LA0LG_0RB0LE_0RD1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF0RD_1RA0RG_0LB0RE_0LD1LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_08 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD1LD_1RE0LC_0RG0LF_1RA1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD1RD_1LE0RC_0LG0RF_1LA1LA_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB1LF_0RD1RF_0RC---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB1RF_0LD1LF_0LC---_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD1LC_0RA0RC_1RA0LF_1LC1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RD1RC_0LA0LC_1LA0RF_1RC1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_11 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RA0LD_1LC1LA_1LD0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LA0RD_1RC1RA_1RD0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_12 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LE0RD_0LB1LD_0RF0LA_1RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RE0LD_0RB1RD_0LF0RA_1LG0LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_13 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RA0LC_0LC1LB_---0RF_1RG1RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0LA0RC_0RC1RB_---0LF_1LG1LF_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_14 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RA0LD_1RA1LB_---0RF_1RA1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LA0RD_1LA1RB_---0LF_1LA1LG_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_15 : ~halts (TM_from_str "1RB1RE_1LC1LE_---1LD_1RE1LF_1LF0RA_1LD1LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_---1RD_1LE1RF_1RF0LA_1RD1RG_0RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3976_16 : ~halts (TM_from_str "1RB1RE_1LC1LG_---1RD_0RE1RE_1LF1RD_0LA1LB_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_---1LD_0LE1LE_1RF1LD_0RA1RB_1RF0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_17 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD0LC_0RA0LD_0RB1RF_0RG1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD0RC_0LA0RD_0LB1LF_0LG1LA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_18 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA1LD_1LB0LC_---0RF_0RC0RG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LA1RD_1RB0RC_---0LF_0LC0LG_0LE1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_19 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RE1LF_1RA0RB_0LG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LE1RF_1LA0LB_0RG0RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_20 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_0RE1LB_---1RF_1LA0RB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RC_0LE1RB_---1LF_1RA0LB_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_21 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RE0LD_1LB1RF_---0LF_0RA1RD_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LE0RD_1RB1LF_---0RF_0LA1LD_0LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_22 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RA_0LF1LB_0RC---_0LG0LB_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD1LA_0RF1RB_0LC---_0RG0RB_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_23 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD---_0RA1LA_0RG1LF_0LB1LE_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD---_0LA1RA_0LG1RF_0RB1RE_1LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3976_24 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD---_0RA1LA_0RG1LF_0LB1LE_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD---_0LA1RA_0LG1RF_0RB1RE_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
