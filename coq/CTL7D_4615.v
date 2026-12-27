(* CTL7D_4615.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4615) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_00 : ~halts (TM_from_str "1RB1RC_1RC1RG_1RD1RE_1LA1LD_1LF1RC_0RC0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1LD1LE_1RA1RD_1RF1LC_0LC0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_01 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LB1LD_1RE0LF_---1RF_1LA0RG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1RB1RD_1LE0RF_---1LF_1RA0LG_0LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RA_1RE0LD_1LF0RC_1LD0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD1LA_1LE0RD_1RF0LC_1RD0RF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_03 : ~halts (TM_from_str "1RB1RE_1LB1LC_1RD1LF_0RE1LD_1RA0LD_0RG0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1LD1RF_0LE1RD_1LA0RD_0LG0LF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_04 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RE1LD_0RA---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LE1RD_0LA---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_05 : ~halts (TM_from_str "1RB1RE_1RC1RB_0LD0RG_0LF1LA_1LF0RE_1LD1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_0RD0LG_0RF1RA_1RF0LE_1RD1LE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_06 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LE1LF_0LB---_1LB0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_1RE1RF_0RB---_1RB0RG_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_07 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LE1LF_0LC---_1LB0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_1RE1RF_0RC---_1RB0RG_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_08 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_1LE1RB_1LD1LB_---1RC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD1LA_1RE1LB_1RD1RB_---1LC_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_09 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LB1RC_1LE0LB_1RA0RC_1RG1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_1RB1LC_1RE0RB_1LA0LC_1LG1LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_10 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LA0LB_1LF1RE_0RA0RG_1RD0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1RA0RB_1RF1LE_0LA0LG_1LD0RC_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_11 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD0LB_1LE1LG_0RF1RA_1LD0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD0RB_1RE1RG_0LF1LA_1RD0LE_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_12 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1LG---_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1RG---_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RG---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LG---_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_14 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RA_1LE0LA_0LD1LC_1RG1LF_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0LD0LA_1RE0RA_0RD1RC_1LG1RF_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_15 : ~halts (TM_from_str "1RB1RF_1RC1RA_0RD0LE_1LD0RC_1LE1LA_0RG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_0LD0RE_1RD0LC_1RE1RA_0LG1LD_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_16 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RF_0LE1LA_1LC1RF_1RE0RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LF_0RE1RA_1RC1LF_1LE0LG_1RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4615_17 : ~halts (TM_from_str "1RB1RG_0RC0RF_0RD---_0RE0LD_1RF1RB_1LA1RE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_0LD---_0LE0RD_1LF1LB_1RA1LE_1RD1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_18 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1LD_1LE1LC_1RF0LE_0RA1RF_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD1RD_1RE1RC_1LF0RE_0LA1LF_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_19 : ~halts (TM_from_str "1RB1RG_1LC---_0RF0LD_0LE1LD_1RC1LE_1RA0LE_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LF0RD_0RE1RD_1LC1RE_1LA0RE_1LC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_20 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LB_0RA1RE_1RF1RD_0LA---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1RB_0LA1LE_1LF1LD_0RA---_0RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_21 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RA1RD_1RB1RE_1LF1RD_0RC0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LA1LD_1LB1LE_1RF1LD_0LC0RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_22 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RD0LC_1RE1RA_1RF0LD_1LB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0LD0RC_1LE1LA_1LF0RD_1RB1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_23 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1RE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4615_24 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
