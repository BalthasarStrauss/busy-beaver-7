(* CTL7D_2415.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2415) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_1RB0RF_0LE1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_1LB0LF_0RE1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_01 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD1RF_1LE0LD_1LA0LD_0RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD1LF_1RE0RD_1RA0RD_0LA1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_02 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RA_1LG1LE_0LF1LD_1RF0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA0LA_1RG1RE_0RF1RD_1LF0LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_03 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD1RF_1RE---_0RF0LA_1LG1RB_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD1LF_1LE---_0LF0RA_1RG1LB_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2415_04 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD1RE_0LE1LD_1LF0RF_1RG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD1LE_0RE1RD_1RF0LF_1LG0RA_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_05 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LB1RF_1LG1LE_1LB0LE_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RB1LF_1RG1RE_1RB0RE_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_06 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD0RC_1LE0LG_1LA0LD_1RA1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD0LC_1RE0RG_1RA0RD_1LA1LB_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_07 : ~halts (TM_from_str "1RB1LB_0LC1RF_1RD1LC_1RE0LD_1RA0RG_1LE1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_1LD1RC_1LE0RD_1LA0LG_1RE1LF_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_08 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LE0RD_0RB1LA_1LF---_0LG0LE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RE0LD_0LB1RA_1RF---_0RG0RE_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_09 : ~halts (TM_from_str "1RB1LB_1LC0RB_1RE0LD_1LC1LG_1RA1RF_1RC---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LB_1LE0RD_1RC1RG_1LA1LF_1LC---_0LE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_10 : ~halts (TM_from_str "1RB1LB_1LC1LA_0RD0LB_1RG1RE_0RF1RG_---1LG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_0LD0RB_1LG1LE_0LF1LG_---1RG_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_11 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LD0LC_1RA1RE_1LF0RG_0LB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_1RD0RC_1LA1LE_1RF0LG_0RB0RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_12 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_0RC0RF_0RG0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_0LC0LF_0LG0RE_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_13 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD1RA_1RE0RF_1LA---_1LB1LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0LD1LA_1LE0LF_1RA---_1RB1RG_0LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_14 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD1LA_1LE0LF_1RB0LD_0LG1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LE_1LD1RA_1RE0RF_1LB0RD_0RG1RD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_15 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LB1RE_1LB0LB_1RG0RF_0RB0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1RB1LE_1RB0RB_1LG0LF_0LB0LA_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_16 : ~halts (TM_from_str "1RB1LB_1RC1RG_0RD0RB_1LE---_1LF0LF_1RC0LE_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_0LD0LB_1RE---_1RF0RF_1LC0RE_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_17 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_1LA0LD_1LA1RE_1LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RA0RD_1RA1LE_1RG0RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_18 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RE_0RG1RE_0RF1LF_0LA1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LE_0LG1LE_0LF1RF_0RA1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_19 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LD1LC_1RE0LE_1RF1LG_1LA1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LG_0RD1RC_1LE0RE_1LF1RG_1RA1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_20 : ~halts (TM_from_str "1RB1LC_0LC1RD_1RG1LA_0RE1RF_0LA0RC_0RD0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_1LG1RA_0LE1LF_0RA0LC_0LD0LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_21 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0LF_1RE0RC_1LF0RA_1LC0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD0RF_1LE0LC_1RF0LA_1RC0RG_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_22 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD0LE_1LE0RA_0LF1LA_1RD1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1LD0RE_1RE0LA_0RF1RA_1LD1RG_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_23 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LG_1RE1RB_1LF---_0LD0LF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RG_1LE1LB_1RF---_0RD0RF_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2415_24 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LG_1RE1RB_1LF---_1LA0LF_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RG_1LE1LB_1RF---_1RA0RF_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
