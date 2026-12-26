(* CTL7D_2325.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2325) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_00 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD0LB_0LE1LD_1RF0LF_1RC0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LE_1RD0RB_0RE1RD_1LF0RF_1LC0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2325_01 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RE0LD_1LB1LC_0RF1LA_1RD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RA_1LE0RD_1RB1RC_0LF1RA_1LD1LG_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_02 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LD1LC_1RA0LD_0LE1RF_1RG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_0RD1RC_1LA0RD_0RE1LF_1LG1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_03 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RE1LD_1LC0LA_1RB1RD_0RG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LE1RD_1RC0RA_1LB1LD_0LG0LA_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_04 : ~halts (TM_from_str "1RB0RC_0RC0LA_1RD1LC_1RE1LF_1LC1LB_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RA_1LD1RC_1LE1RF_1RC1RB_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_05 : ~halts (TM_from_str "1RB0RC_0RC0RE_1LD1RC_1LB1LF_1LG0LD_1RA1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LE_1RD1LC_1RB1RF_1RG0RD_1LA1RE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_06 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD1LF_0RE1LG_1LB0LB_1LA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1LD1RF_0LE1RG_1RB0RB_1RA1LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_07 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LC0LD_1RA0LD_1RB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1LE1RD_0RC0RD_1LA0RD_1LB0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_08 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LD1LC_1RE0LE_0RF0LG_1LA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_0RD1RC_1LE0RE_0LF0RG_1RA0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_09 : ~halts (TM_from_str "1RB0RC_1LC0LC_1LD1LC_0RE1LF_---1RF_1RB0RG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1RD1RC_0LE1RF_---1LF_1LB0LG_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_10 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LD0LD_1RE0LC_1RB0RF_1RG---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RD0RD_1LE0RC_1LB0LF_1LG---_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_11 : ~halts (TM_from_str "1RB0RC_1LC0RD_1LF0LD_1RE0LE_1RF0LG_0LA0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1RF0RD_1LE0RE_1LF0RG_0RA0RB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_12 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA0RD_1RC0LE_1LD0LF_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA0LD_1LC0RE_1RD0RF_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_13 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA1LD_0RE0LF_1RG0LB_1LD1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA1RD_0LE0RF_1LG0RB_1RD1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_14 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0RE0LE_1LD0LB_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_0LE0RE_1RD0RB_1LG---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_15 : ~halts (TM_from_str "1RB0RC_1LC1LD_---0RD_0LE1LD_1RF0LF_1RG1LC_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_---0LD_0RE1RD_1LF0RF_1LG1RC_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2325_16 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RB0LD_1LE1RF_0LB1LG_0RA0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LB0RD_1RE1LF_0RB1RG_0LA0LF_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_17 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LA1LD_0RB0LD_1RF1RE_1RD0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RA1RD_0LB0RD_1LF1LE_1LD0LG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_18 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LA1LD_0RB0LD_1RG1LF_---1RB_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RA1RD_0LB0RD_1LG1RF_---1LB_1LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_19 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1RA0LG_0RF---_0LA1RC_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_1LA0RG_0LF---_0RA1LC_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_20 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RG1LD_1LA0RF_---0LC_1RA0LB_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LG1RD_1RA0LF_---0RC_1LA0RB_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_21 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD1RA_1LE0LE_1LF1LD_1RC0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LD1LA_1RE0RE_1RF1RD_1LC0LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_22 : ~halts (TM_from_str "1RB0RD_0LC---_0RF1LD_0LE1LD_1RC0LG_1LE0RD_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_0LF1RD_0RE1RD_1LC0RG_1RE0LD_1LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_23 : ~halts (TM_from_str "1RB0RD_0LC1RB_0LD1LC_1RE0LE_1RF0LG_1RB0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LB_0RD1RC_1LE0RE_1LF0RG_1LB0RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2325_24 : ~halts (TM_from_str "1RB0RD_0RC0LB_1RD1RG_1LE1RA_1LB1LF_0LE0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RB_1LD1LG_1RE1LA_1RB1RF_0RE0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
