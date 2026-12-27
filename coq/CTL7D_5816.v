(* CTL7D_5816.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5816) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_00 : ~halts (TM_from_str "1RB0RF_0LC1LA_---1LD_1LE0LD_0RB0RG_1LC1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RA_---1RD_1RE0RD_0LB0LG_1RC1LG_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_01 : ~halts (TM_from_str "1RB0RF_0LC1LA_1LE1LD_0RE0LC_1RA0LF_0LD0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RA_1RE1RD_0LE0RC_1LA0RF_0RD0RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_02 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE1LD_0LE1RF_0RA0LG_1RC0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_1RE1RD_0RE1LF_0LA0RG_1LC0LD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_03 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RE1LD_1LE1LB_1LF0RA_1LC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LE1RD_1RE1RB_1RF0LA_1RC1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_04 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RF1RB_---1LE_1LB0LE_1RG1RF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LF1LB_---1RE_1RB0RE_1LG1LF_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_05 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD1LB_1RA0LE_1LF0RC_0LG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LD1RB_1LA0RE_1RF0LC_0RG0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_06 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LE1LD_1LB0LD_0RA---_0RD1RF_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RE1RD_1RB0RD_0LA---_0LD1LF_0LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_07 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LF1LD_1LE1RG_0RB0LB_1RA0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RF1RD_1RE1LG_0LB0RB_1LA0RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_0LE0LC_1LB1LG_0RA1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA0RD_0RE0RC_1RB1RG_0LA1LE_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1RD1LE_1LC0LC_1LA0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF0RD_1LD1RE_1RC0RC_1RA0LG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_10 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LA1RD_---1RE_0RC1RF_1LC0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1RA1LD_---1LE_0LC1LF_1RC0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_11 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LE0LD_1RA0LC_0LF0RC_0RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RE0RD_1LA0RC_0RF0LC_0LD1LG_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_12 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RF_0RA0LE_0LG0LC_0RB1RC_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LF_0LA0RE_0RG0RC_0LB1LC_0RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_13 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD1RA_1LC1LE_---1LA_1RA0RG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD1LA_1RC1RE_---1RA_1LA0LG_0LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_14 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD1LA_1LE1RD_1RF0LE_0LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD1RA_1RE1LD_1LF0RE_0RG0LA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_15 : ~halts (TM_from_str "1RB0RF_1RC0RC_0LD0LG_1LD1LE_0LE1RA_0RB0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_0RD0RG_1RD1RE_0RE1LA_0LB0LF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_16 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1LG_1RE1RD_1LF0LE_1RA1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1RG_1LE1LD_1RF0RE_1LA1RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_17 : ~halts (TM_from_str "1RB0RF_1RC1RA_0RD1LA_1LE0RB_1LC0LD_1RG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_0LD1RA_1RE0LB_1RC0RD_1LG0RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_18 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD1LA_0RE0RF_1LB---_1LF0RA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD1RA_0LE0LF_1RB---_1RF0LA_1LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_19 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LF0LD_0RE1LF_0RB1RE_1LD0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RF0RD_0LE1RF_0LB1LE_1RD0RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5816_20 : ~halts (TM_from_str "1RB0RG_0RC0LG_1RD---_1RE1RD_1RF1LA_1LG1LF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RG_1LD---_1LE1LD_1LF1RA_1RG1RF_0LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_21 : ~halts (TM_from_str "1RB0RG_0RC0RG_1LD1LF_0RE0LG_1LC1RE_1LA0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LG_1RD1RF_0LE0RG_1RC1LE_1RA0RC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_22 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD1RC_0RE1RA_1LF0RD_0LA0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1LD1LC_0LE1LA_1RF0LD_0RA0RB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_23 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RA1LD_0LC0LB_0LF1RD_1RG1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0LA1RD_0RC0RB_0RF1LD_1LG1LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5816_24 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD1RC_1LE1RD_1RA0LF_1LE0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD1LC_1RE1LD_1LA0RF_1RE0RF_0LB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
