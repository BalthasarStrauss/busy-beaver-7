(* CTL7D_3329.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3329) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_00 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LD1LB_1LE0LF_1LF---_1RG0LB_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1RD1RB_1RE0RF_1RF---_1LG0RB_0LD0LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_01 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LA1RD_0RC1LE_---0RA_0LG0RB_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1RA1LD_0LC1RE_---0LA_0RG0LB_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_02 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LA0LB_1LB1RE_1RA0RD_---1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1RA0RB_1RB1LE_1LA0LD_---1LG_0LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_03 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LA1LD_1LE1LC_1RA0LB_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_0RA1RD_1RE1RC_1LA0RB_---0LG_0LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_04 : ~halts (TM_from_str "1RB1LF_1LC1LF_1LA1RD_0RC1LE_---0RA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RF_1RA1LD_0LC1RE_---0LA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_05 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LG1RD_0RB1RE_1LE1RF_0LA0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0RG1LD_0LB1LE_1RE1LF_0RA0RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_06 : ~halts (TM_from_str "1RB1LF_1LC1RD_---0RD_0RE1LA_1RF1LE_1LG0RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_---0LD_0LE1RA_1LF1RE_1RG0LG_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_---1LA_1LC0RE_1RF1RB_1LA0RG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_---1RA_1RC0LE_1LF1LB_1RA0LG_0LD0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_08 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LA0RD_0RD1RE_1LF1RA_---0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RA0LD_0LD1LE_1RF1LA_---0RG_0RB0RE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_09 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LA1LA_0RB1RE_1RD0LD_0LG0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RA1RA_0LB1LE_1LD0RD_0RG0RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF0LD_1LA---_0RA1RF_0LG0LC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RF0RD_1RA---_0LA1LF_0RG0RC_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA---_1LB0RA_0LE0LC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA---_1RB0LA_0RE0RC_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_12 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RE_1RE0LF_0LD0RG_1RG0LA_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LE_1LE0RF_0RD0LG_1LG0RA_1LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_13 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1RE0LB_1LF1RG_1LC1LA_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1LE0RB_1RF1LG_1RC1RA_1RB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_14 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0RE_0LA1LD_1RB1LB_0LE1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD0LE_0RA1RD_1LB1RB_0RE1RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_15 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RE_0RB0LC_1RF---_0RB0RD_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD0LE_0LB0RC_1LF---_0LB0LD_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_16 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_17 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD1RG_0RE1LD_1LF1RA_0LA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1LD1LG_0LE1RD_1RF1LA_0RA0RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3329_18 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD0RG_1RE1RB_1LA0LG_1LA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD0LG_1LE1LB_1RA0RG_1RA0RF_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_19 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_1RA0LC_1RF0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_1LA0RC_1LF0LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_20 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1LE_1LE0LB_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1RE_1RE0RB_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_21 : ~halts (TM_from_str "1RB1LG_0LC0LB_0RE1LD_0LB0LA_1RE1LF_1RA0RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RB_0LE1RD_0RB0RA_1LE1RF_1LA0LF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_22 : ~halts (TM_from_str "1RB1LG_0LC0LD_---1LA_0RE1RD_1RF0LA_1LG0LD_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_---1RA_0LE1LD_1LF0RA_1RG0RD_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3329_23 : ~halts (TM_from_str "1RB1LG_0LC1RE_---1LD_1LA1LD_1RB1RF_1LC0RA_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_---1RD_1RA1RD_1LB1LF_1RC0LA_0RF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3329_24 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD0LC_1LA0RF_1LF0RB_1RD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RD0RC_1RA0LF_1RF0LB_1LD0RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
