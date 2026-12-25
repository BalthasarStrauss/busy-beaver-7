(* CTL7D_563.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 563) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_00 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB0LD_1LE0RF_1LF0LE_0RF0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB0RD_1RE0LF_1RF0RE_0LF0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_563_01 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RD1LC_---0RE_1RF1LG_0LG1RE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1LD1RC_---0LE_1LF1RG_0RG1LE_1LA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_02 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RF1LD_1LE0LE_1RA0LD_---0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1LF1RD_1RE0RE_1LA0RD_---0LG_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_03 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LB1LC_1LF0RE_0RB1LA_1LG---_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RB1RC_1RF0LE_0LB1RA_1RG---_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_04 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LF0LB_1RE---_1RF0RA_1LG1RG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RF0RB_1LE---_1LF0LA_1RG1LG_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_05 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LF0LB_1RE0LE_1RC1LG_0LD1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RF0RB_1LE0RE_1LC1RG_0RD1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_06 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LF0LB_1RE0LE_1RC1LG_0LD1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RF0RB_1LE0RE_1LC1RG_0RD1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_07 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LG1LD_1RE0LE_1RG1LF_---0LD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RG1RD_1LE0RE_1LG1RF_---0RD_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_08 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LB1LD_1LC1LG_1RB1RF_1RA0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_0RB1RD_1RC1RG_1LB1LF_1LA0LD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_563_09 : ~halts (TM_from_str "1RB0RC_1LA0RE_1RD1LC_---1RE_1LF1RA_1LA1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_1LD1RC_---1LE_1RF1LA_1RA1RG_0RA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_10 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RE0LD_1LC0LG_0LB1LF_1RA1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_0LE0RD_1RC0RG_0RB1RF_1LA1RB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_11 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LC0LD_1RA0LD_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1LE1RD_0RC0RD_1LA0RD_1LB0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_12 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LE---_0RA0LG_0LA0LC_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1LE1RD_0RE---_0LA0RG_0RA0RC_1RF0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_13 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LD1LC_1RE0LE_1RF1LA_1LC1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LG_0RD1RC_1LE0RE_1LF1RA_1RC1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_14 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LD1LC_1RE0LE_1RF1LA_1LC1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LG_0RD1RC_1LE0RE_1LF1RA_1RC1RB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_15 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LE0LD_1LC0RA_1RF0LC_0LD0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LG_1RE0RD_1RC0LA_1LF0RC_0RD0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_16 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LE0LD_1LE0LF_0RF0LC_1RA1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LG_1RE0RD_1RE0RF_0LF0RC_1LA1LF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_17 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_18 : ~halts (TM_from_str "1RB0RC_1LA1LC_0RF1LD_0LE1RB_1RC0LG_---1RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_0LF1RD_0RE1LB_1LC0RG_---1LG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_19 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LF1RD_1LE1RA_---0LF_1LG1LE_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_1RF1LD_1RE1LA_---0RF_1RG1RE_1LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_20 : ~halts (TM_from_str "1RB0RC_1LA1LC_1RD1LC_0RG1LE_---0LF_1RD0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_1LD1RC_0LG1RE_---0RF_1LD0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_21 : ~halts (TM_from_str "1RB0RC_1LA1LC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_22 : ~halts (TM_from_str "1RB0RC_1LA1LD_1RF1LD_0LE1LC_0LB1LB_---1RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RD_1LF1RD_0RE1RC_0RB1RB_---1LG_1RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_23 : ~halts (TM_from_str "1RB0RC_1LA1LE_1LD1RC_1RD0LE_0LB0RF_1RA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_1RD1LC_1LD0RE_0RB0LF_1LA0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_563_24 : ~halts (TM_from_str "1RB0RC_1LA1RA_0RB0LD_1LE---_1LF1LG_0LB1LF_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_0LB0RD_1RE---_1RF1RG_0RB1RF_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
