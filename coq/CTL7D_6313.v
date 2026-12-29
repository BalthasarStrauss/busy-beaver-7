(* CTL7D_6313.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6313) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LE1RD_0RF0RC_1RF0LG_0RB---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0RE1LD_0LF0LC_1LF0RG_0LB---_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_01 : ~halts (TM_from_str "1RB0LG_1LC1RC_1LF0LD_0RE0RF_0LC0LA_0RA1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_1RF0RD_0LE0LF_0RC0RA_0LA1RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_02 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD1RF_---0LE_1LB1LA_1RC1RG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1RD1LF_---0RE_1RB1RA_1LC1LG_0LF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_03 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LC0LD_0LG1LE_0LF1LD_1RG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RC0RD_0RG1RE_0RF1RD_1LG---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_04 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD0LC_1LF1LE_1LC0LE_1LA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD0RC_1RF1RE_1RC0RE_1RA1RG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_05 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD---_1LE0RD_0RA0LF_0LF0LE_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_1LD---_1RE0LD_0LA0RF_0RF0RE_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_06 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD---_0LD1RA_0RB0RF_1LG0RA_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD---_0RD1LA_0LB0LF_1RG0LA_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_07 : ~halts (TM_from_str "1RB0RC_0RC1LC_0RD0LG_0RE0RB_1LF---_0LF1RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RC_0LD0RG_0LE0LB_1RF---_0RF1LA_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_08 : ~halts (TM_from_str "1RB0RD_1LC---_1RE0LD_0RE1LD_0LF1RC_0LG0RA_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LE0RD_0LE1RD_0RF1LC_0RG0LA_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6313_09 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD0LB_1RE0LA_1RA1RF_0LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD0RB_1LE0RA_1LA1LF_0RA0LG_1LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_10 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LA---_0RE0RD_1RF0LF_1LF0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RD_1RA---_0LE0LD_1LF0RF_1RF0RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE1LD_1LE0LG_0RF0LE_0LB1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE1RD_1RE0RG_0LF0RE_0RB1LF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_12 : ~halts (TM_from_str "1RB0RF_0LB1LC_0LD0LE_0RA1LF_0RD---_0LG0RD_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1RC_0RD0RE_0LA1RF_0LD---_0RG0LD_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0RC_1LE0LF_0RB0LF_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD0LC_1RE0RF_0LB0RF_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE1LF_1RA1LB_1RB1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE1RF_1LA1RB_1LB1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_15 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB1LD_1RD1RE_0RG1RA_1LE---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RB1RD_1LD1LE_0LG1LA_1RE---_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_16 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LD_1LE0LC_1LA0LG_1LD0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RD_1RE0RC_1RA0RG_1RD0LA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_17 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LD1RC_1LE0LE_0RF1LD_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RD1LC_1RE0RE_0LF1RD_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_18 : ~halts (TM_from_str "1RB0RG_0LC1RF_0LA1LD_0RD0LE_1LF1LA_0RA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_0RA1RD_0LD0RE_1RF1RA_0LA0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_1RE0LF_1LF0LB_0RA1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---1RD_1LE0RF_1RF0RB_0LA1RG_0RF0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_20 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LF0LD_1LE0RE_1RB1LB_0RA1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1RF0RD_1RE0LE_1LB1RB_0LA1RE_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_21 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD0LD_1RE0LG_1LF1LE_0RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1LD0RD_1LE0RG_1RF1RE_0LA0RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_22 : ~halts (TM_from_str "1RB1LA_1LC0RC_0LF1RD_0RB1RE_1RD0LG_---0LA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0RF1LD_0LB1LE_1LD0RG_---0RA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_23 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD0LG_0RE1RC_1LF---_0LF0LA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD0RG_0LE1LC_1RF---_0RF0RA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6313_24 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_1RA0LE_1LA1LG_1RB0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_1LA0RE_1RA1RG_1LB0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
