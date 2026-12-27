(* CTL7D_2688.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2688) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2688_00 : ~halts (TM_from_str "1RB1LC_1LC1LB_0RD0LC_1LE1RF_1LA0RB_---1RG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0LD0RC_1RE1LF_1RA0LB_---1LG_0LE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_01 : ~halts (TM_from_str "1RB1LC_1LC1RF_---1LD_0LE1LB_0LF0LE_0RG0LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_---1RD_0RE1RB_0RF0RE_0LG0RA_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_02 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LC1LF_---1RB_0RE1RG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RC1RF_---1LB_0LE1LG_1LC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_03 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RD_0RE1LF_0RG1LF_1RB0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LD_0LE1RF_0LG1RF_1LB0RA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_04 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0LB0LE_0LG0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0RB0RE_0RG0LD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_05 : ~halts (TM_from_str "1RB1LD_0LC1RE_0LD1LC_1LA0LA_1RF1RB_---0RG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_0RD1RC_1RA0RA_1LF1LB_---0LG_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_06 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LE_0RF1LF_1RG0RC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD1LE_0RA0RE_0LF1RF_1LG0LC_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_07 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_1RC0LA_1LB0RG_1LA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RF_1RD1LE_1LC0RA_1RB0LG_1RA1LF_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_08 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RA_0RE---_1LG1LF_0LE0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LA_0LE---_1RG1RF_0RE0RC_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_09 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD0RB_0LE0LG_1LA0LF_1RG---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RD0LB_0RE0RG_1RA0RF_1LG---_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2688_10 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1LF_1LB1LA_1LA0LD_1RG0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1RF_1RB1RA_1RA0RD_1LG0RA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_11 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0LE_1LA0LG_0RA0LF_---0RD_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD0RE_1RA0RG_0LA0RF_---0LD_0RC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_12 : ~halts (TM_from_str "1RB1LD_0RC1RF_1RD0RD_1LE0RG_0LF0LE_0RA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1LD0LD_1RE0LG_0RF0RE_0LA0RD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_13 : ~halts (TM_from_str "1RB1LD_1LC---_1LF0RA_0RE1RE_0RF0LB_0RG0LA_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RF0LA_0LE1LE_0LF0RB_0LG0RA_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_14 : ~halts (TM_from_str "1RB1LD_1LC0LA_1RG0LD_1RE1LA_1RF0RG_---0RC_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_1LG0RD_1LE1RA_1LF0LG_---0LC_1LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_15 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RD0LB_0RG1RE_1LA0RF_0LF1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_1LD0RB_0LG1LE_1RA0LF_0RF1LD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_16 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RD0LB_1RF0RE_1RD0RG_0LA---_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_1LD0RB_1LF0LE_1LD0LG_0RA---_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_17 : ~halts (TM_from_str "1RB1LD_1LC0LG_0RD1LB_1RF1RE_0RB1RF_---0RA_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_0LD1RB_1LF1LE_0LB1LF_---0LA_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_18 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LD1LC_1RB0LE_1RG1LF_0LG0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1RD1RC_1LB0RE_1LG1RF_0RG0LF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_19 : ~halts (TM_from_str "1RB1LD_1LC0RD_---1LA_1RG1LE_0LF0LC_1RE1LF_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_---1RA_1LG1RE_0RF0RC_1LE1RF_1LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_20 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD0LD_0LE1LC_1RA1LC_1RG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD0RD_0RE1RC_1LA1RC_1LG0LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_21 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_0LF0LG_1RD0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_0RF0RG_1LD0LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_22 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_1RE0LC_0LF0RA_---1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LE1RA_1LE0RC_0RF0LA_---1RG_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2688_23 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RF1LD_1LA0LC_0RA1RF_0RG1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LF1RD_1RA0RC_0LA1LF_0LG1LB_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2688_24 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LE0RA_0LC0LG_1RF---_1LG1RB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RE0LA_0RC0RG_1LF---_1RG1LB_1RB1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
