(* CTL7D_1179.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1179) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_00 : ~halts (TM_from_str "1RB1LF_0LC0LG_0RD0LC_1RE---_1LA0RC_1LB0LE_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RG_0LD0RC_1LE---_1RA0LC_1RB0RE_0RF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_01 : ~halts (TM_from_str "1RB1LF_0LC0LG_0RD0LC_1RE---_1LA0RC_1LB0LE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RG_0LD0RC_1LE---_1RA0LC_1RB0RE_0RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_02 : ~halts (TM_from_str "1RB1LF_0LC0LG_0RD0LC_1RE---_1LA0RC_1LB0LE_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RG_0LD0RC_1LE---_1RA0LC_1RB0RE_0RF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1179_03 : ~halts (TM_from_str "1RB1LF_0LC0LG_1LB1RD_1RE1RG_1LA0LA_---0LE_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RG_1RB1LD_1LE1LG_1RA0RA_---0RE_1LG1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_04 : ~halts (TM_from_str "1RB1LF_0LC0LG_1LD1LC_0RE0LA_0RA1RE_1RA0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RG_1RD1RC_0LE0RA_0LA1LE_1LA0RB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_05 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RE1RD_1LE---_1RG0LF_1RA0LA_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RG_1LE1LD_1RE---_1LG0RF_1LA0RA_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_06 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LE0RD_1LC0RA_1LF0LC_1RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LC_1RE0LD_1RC0LA_1RF0RC_1LC1RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_07 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LE1RD_1RC1RG_1LA0LE_1LC0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LC_1RE1LD_1LC1LG_1RA0RE_1RC0RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_08 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RE1RD_0RB---_1RF1RG_1LG0LA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LC_1LE1LD_0LB---_1LF1LG_1RG0RA_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1179_09 : ~halts (TM_from_str "1RB1LF_0LC0RD_---1LA_1RE0RG_1RB0LE_1LD1LB_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_---1RA_1LE0LG_1LB0RE_1RD1RB_0LD1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_10 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LE1LD_1RE0LA_1RG1RA_1LD0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0RE1RD_1LE0RA_1LG1LA_1RD0RC_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_11 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LG1LD_1RE1LA_1LC1RE_---0LC_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0RG1RD_1LE1RA_1RC1LE_---0RC_1LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_12 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RE1LA_1LC1RD_---0LA_1RG0LB_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0LE1RA_1RC1LD_---0RA_1LG0RB_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0LB_1RE0LE_1RC1LG_0LD1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0RB_1LE0RE_1LC1RG_0RD1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0LB_1RE0LE_1RC1LG_1RE0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0RB_1LE0RE_1LC1RG_1LE0LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_15 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0LB_1RE0LE_1RC1LG_1RE1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0RB_1LE0RE_1LC1RG_1LE1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_16 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LB_1LE1RF_1RE0RA_1LG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA1RB_1RE1LF_1LE0LA_1RG1LB_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_17 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LC_1RE1LE_1RB1RC_---0LG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA1RC_1LE1RE_1LB1LC_---0RG_0RE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_18 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RF0LD_1LE0RE_1LA1RG_0LB1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1LF0RD_1RE0LE_1RA1LG_0RB1RD_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_19 : ~halts (TM_from_str "1RB1LF_0LC0RE_---0LD_1LA1LE_0RF0RC_1RG0LA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_---0RD_1RA1RE_0LF0LC_1LG0RA_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_20 : ~halts (TM_from_str "1RB1LF_0LC0RE_---0LD_1RE1LE_1RA0LD_0LB1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_---0RD_1LE1RE_1LA0RD_0RB1RG_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_21 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RA1LD_1LB0LA_0RC1RE_0LG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_0LA1RD_1RB0RA_0LC1LE_0RG---_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_22 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA1RD_1RE0RA_1RF0LG_1RC0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA1LD_1LE0LA_1LF0RG_1LC0RA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_23 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA1RD_1RE0RA_1RF0LG_1RC0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA1LD_1LE0LA_1LF0RG_1LC0RA_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1179_24 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LC_0RE0LA_0RA1RE_0LB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RC_0LE0RA_0LA1LE_0RB0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
