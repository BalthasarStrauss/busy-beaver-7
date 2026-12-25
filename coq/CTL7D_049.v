(* CTL7D_049.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 49) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LE---_1LB0LC_0RG0LF_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD0LF_1RE---_1RB0RC_0LG0RF_1LB1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LE---_1LB0LC_0RG1RB_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD0LF_1RE---_1RB0RC_0LG1LB_0RC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LE---_1LB0LC_0RG1RB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD0LF_1RE---_1RB0RC_0LG1LB_1LB1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LE---_1LB0LC_1RG0LF_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD0LF_1RE---_1RB0RC_1LG0RF_0RB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LE---_1LB0LC_1RG1RB_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD0LF_1RE---_1RB0RC_1LG1LB_1RC1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LE1RG_1LB0LC_1RA1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD0LF_1RE1LG_1RB0RC_1LA1LB_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RB_0LF0LE_0LC---_0RA1LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LB_0RF0RE_0RC---_0LA1RG_0RF0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RB_0LF1LE_1LB---_0RA1LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LB_0RF1RE_1RB---_0LA1RG_0RF0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RG_1LF1LE_0LD0RC_0RE0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LG_1RF1RE_0RD0LC_0LE0RC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RG_1LE---_1LB0LF_0RD1LA_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LG_1RE---_1RB0RF_0LD1RA_0RF1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RG_1LE---_1LB0LF_0RD1LA_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LG_1RE---_1RB0RF_0LD1RA_1RE1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0LC1LE_1LC1RA_0RG1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LF_0RC1RE_1RC1LA_0LG1RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_12 : ~halts (TM_from_str "1RB0LD_1RC0RC_1RD1RF_1LA1LE_0LA0LF_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1LD1LF_1RA1RE_0RA0RF_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_13 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LD1RF_0LA0RE_0RG1LC_1LB0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RD1LF_0RA0LE_0LG1RC_1RB0LB_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_14 : ~halts (TM_from_str "1RB0LD_1RC0RD_1RD---_1LA1LE_1RF1LD_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1LD---_1RA1RE_1LF1RD_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_15 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LA_1RG1LC_1RB0RF_0LC---_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RA_1LG1RC_1LB0LF_0RC---_0LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_16 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LD_0LG1LC_---1LF_0RG0RC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RD_0RG1RC_---1RF_0LG0LC_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_17 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LD_0LG1LC_---1RF_0RG0RC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RD_0RG1RC_---1LF_0LG0LC_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_18 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LD_0LG1LC_0LE1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RD_0RG1RC_0RE1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_19 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LD_0LG1LC_0RG1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RD_0RG1RC_0LG1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_20 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RC_0RE0LC_1RF1LF_1RG0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LC_0LE0RC_1LF1RF_1LG0RG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_21 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LE_1LF0LC_1LC0RG_1RE---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RE_1RF0RC_1RC0LG_1LE---_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_22 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RA_1LG1LE_0RF---_0RD0RC_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LA_1RG1RE_0LF---_0LD0LC_1RC0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_049_23 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LC_0LA1RE_0LC1RG_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RC_0RA1LE_0RC1LG_---0LG_0LE1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_24 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD---_1LE1LD_1RG0LF_1RE1LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD---_1RE1RD_1LG0RF_1LE1RA_0LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
