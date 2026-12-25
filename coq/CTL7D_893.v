(* CTL7D_893.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 893) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_893_00 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LE0LD_1LE---_1RF0LA_0RB1LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1RE0RD_1RE---_1LF0RA_0LB1RG_0RE1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_01 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RC0LD_1RE1LA_1LD---_1RG1RB_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1LC0RD_1LE1RA_1RD---_1LG1LB_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_02 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RD1LD_0RA0LE_0LG0LC_0LD1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1LD1RD_0LA0RE_0RG0RC_0RD1LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_03 : ~halts (TM_from_str "1RB1LB_1LC0RG_---0LD_1RE1LD_0RF1LG_1RA0LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_---0RD_1LE1RD_0LF1RG_1LA0RF_0LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_893_04 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LE0LD_0LE---_1LF0LG_1RG0RA_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_0RE0RD_0RE---_1RF0RG_1LG0LA_1LE0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_05 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LA0LD_1LE0LA_0RF1RA_0LB1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RA0RD_1RE0RA_0LF1LA_0RB1LE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_06 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD1RC_1RB1LE_1LD1LF_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD1LC_1LB1RE_1RD1RF_1RA0RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_07 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RA1LD_1RE1LG_0RA0LF_---1LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1LA1RD_1LE1RG_0LA0RF_---1RE_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_08 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RA1LD_1RE1LG_1LC0LF_---1LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1LA1RD_1LE1RG_1RC0RF_---1RE_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_09 : ~halts (TM_from_str "1RB1LB_1LC1LA_1LD0LC_1RE0RB_---1RF_1RG0RE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1RD0RC_1LE0LB_---1LF_1LG0LE_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_10 : ~halts (TM_from_str "1RB1LB_1LC1LA_1LD0LC_1RE1LB_---1RF_1RG0RE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1RD0RC_1LE1RB_---1LF_1LG0LE_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_11 : ~halts (TM_from_str "1RB1LB_1LC1LA_1LD0LC_1RE1LB_---1RF_1RG0RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1RD0RC_1LE1RB_---1LF_1LG0LE_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_12 : ~halts (TM_from_str "1RB1LB_1LC1LA_1LD0LC_1RE1RB_---1RF_1RG0RE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1RD0RC_1LE1LB_---1LF_1LG0LE_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_13 : ~halts (TM_from_str "1RB1LB_1LC1LA_1LD1RC_0RE0LB_0RA1RF_---0RG_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1RD1LC_0LE0RB_0LA1LF_---0LG_0LE0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_14 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RD0LB_1RB0RE_1RD1RF_0RG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LD0RB_1LB0LE_1LD1LF_0LG1LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_15 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RD0LB_1RG1RE_1LB1RF_0RB0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LD0RB_1LG1LE_1RB1LF_0LB0LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_16 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RD0LB_1RG1RE_1LB1RF_1RB0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LD0RB_1LG1LE_1RB1LF_1LB0LD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_17 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RE0LD_1LA0LG_1LA0RF_0RE1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LE0RD_1RA0RG_1RA0LF_0LE1RC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_18 : ~halts (TM_from_str "1RB1LB_1LC1LB_0RD0LC_1RB1RE_---0RF_1RG1RF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RB_0LD0RC_1LB1LE_---0LF_1LG1LF_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_19 : ~halts (TM_from_str "1RB1LB_1LC1LC_0LG0LD_1LE0LB_1RF1LE_1LA0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RC_0RG0RD_1RE0RB_1LF1RE_1RA0LE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_20 : ~halts (TM_from_str "1RB1LB_1LC1LD_1LA0LC_0RA1RE_1RF0RD_1RG1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_1RA0RC_0LA1LE_1LF0LD_1LG1LD_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_21 : ~halts (TM_from_str "1RB1LB_1LC1LD_1RD0LB_1RB1RE_1LB0RF_1RG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_1LD0RB_1LB1LE_1RB0LF_1LG1LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_22 : ~halts (TM_from_str "1RB1LB_1LC1LD_1RE1RA_1LA0LB_0RA0RF_0RG1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_1LE1LA_1RA0RB_0LA0LF_0LG1LC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_23 : ~halts (TM_from_str "1RB1LB_1LC1LE_0RF1LD_1RE0LG_0LB0LA_---1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_0LF1RD_1LE0RG_0RB0RA_---1LG_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_893_24 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LF0LD_1LA0LG_1RF1LE_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1RF0RD_1RA0RG_1LF1RE_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
