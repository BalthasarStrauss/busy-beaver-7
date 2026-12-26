(* CTL7D_2058.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2058) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_00 : ~halts (TM_from_str "1RB0LG_1LC1LD_---1LA_0RE0LD_0LF0RF_1LG1RF_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_---1RA_0LE0RD_0RF0LF_1RG1LF_1LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_01 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD1LB_0RF0RE_1RA1RD_0LA0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1LD1RB_0LF0LE_1LA1LD_0RA0RC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_02 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA1LA_---1RE_0RF0LG_1LF1RC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA1RA_---1LE_0LF0RG_1RF1LC_1LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_03 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LG0LD_1RA0RE_1RF---_1LG0RC_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RG0RD_1LA0LE_1LF---_1RG0LC_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RB1LD_1LB1LF_1RF1RB_---0RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LB1RD_1RB1RF_1LF1LB_---0LA_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD0LC_1RD0RE_1LF1RA_1RG---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD0RC_1LD0LE_1RF1LA_1LG---_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_06 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD1LC_0RE1RD_1LF1RA_1RA---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD1RC_0LE1LD_1RF1LA_1LA---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_07 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RB0RD_---1LE_1LA0LE_0RB1RA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LB0LD_---1RE_1RA0RE_0LB1LA_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_08 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LG0RD_1RA1RE_1LF0LC_1RC0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1RG0LD_1LA1LE_1RF0RC_1LC0RF_---1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_09 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RC_0LE1RA_0LF0RG_0RA1LF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LC_0RE1LA_0RF0LG_0LA1RF_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_10 : ~halts (TM_from_str "1RB0LG_1RC0LG_1RD1RA_1LE---_0LF0LE_1RF0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1LD1LA_1RE---_0RF0RE_1LF0LA_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_11 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RE_0LE---_1LD1RF_1LG0RB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LE_0RE---_1RD1LF_1RG0LB_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_12 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB---_0RE1LD_1LF1LA_1LG1LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB---_0LE1RD_1RF1RA_1RG1RC_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_13 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD0RA_1LB1RD_1LB0LF_---1LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD0LA_1RB1LD_1RB0RF_---1RG_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_14 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD1RD_1RE0RE_1LF0LA_0LD0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD1LD_1LE0LE_1RF0RA_0RD0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_15 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RB_0LD0LE_0LF1LA_---0RC_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LB_0RD0RE_0RF1RA_---0LC_1RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_16 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD1RB_1LE0RG_1LF---_1LA1LA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD1LB_1RE0LG_1RF---_1RA1RA_0LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_17 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LC0RB_1LE1LA_0LA0RF_---0RC_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RC0LB_1RE1RA_0RA0LF_---0LC_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_18 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RF_1LA0LE_1LB1LF_0LA1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD0LF_1RA0RE_1RB1RF_0RA1LB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_19 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RB_1LA0LC_1LF1LC_0LA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LB_1RA0RC_1RF1RC_0RA0RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_20 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LG_1LE---_0RF0LC_1LA1RF_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB0RC_1RD1RG_1RE---_0LF0RC_1RA1LF_1RG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_21 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF0LD_0LE0RG_1LF1RC_1RA---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF0RD_0RE0LG_1RF1LC_1LA---_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2058_22 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_0RF---_1LF1LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_0LF---_1RF1RB_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2058_23 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LC1RD_1RA0LE_1LB0LD_1RC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1RC1LD_1LA0RE_1RB0RD_1LC0LG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2058_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LA_1LF1LB_1RC1LD_1RG1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_0RE1RA_1RF1RB_1LC1RD_1LG1LB_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
