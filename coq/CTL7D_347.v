(* CTL7D_347.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 347) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_00 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RG1RB_1LA1RC_---0LF_1LG1LE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LG1LB_1RA1LC_---0RF_1RG1RE_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_347_01 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1LD_1RA0LF_0LC1RF_0RG0LA_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_---1RD_1LA0RF_0RC1LF_0LG0RA_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_02 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA0LD_0LC0RD_1RF0RF_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA0RD_0RC0LD_1LF0LF_0LA0RG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_03 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA0LD_1RC1LG_0RA0LF_---1RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA0RD_1LC1RG_0LA0RF_---1LA_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_04 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RD1LC_1RB1LA_1RF0LD_0RG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1LD1RC_1LB1RA_1LF0RD_0LG0LA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_05 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RF0LD_1LA1LG_0RB0LF_1RB1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1LF0RD_1RA1RG_0LB0RF_1LB1LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA0LD_1LE0RD_1RE0LB_0RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RA0RD_1RE0LD_1LE0RB_0LB0LG_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA0RD_---1LE_1RF0LA_1RG0RB_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RA0LD_---1RE_1LF0RA_1LG0LB_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RA0LD_0LE1LD_1RC1LE_0RG1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LA0RD_0RE1RD_1LC1RE_0LG1LA_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_09 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA1LD_0LE1LF_0RF1LC_1RG1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA1RD_0RE1RF_0LF1RC_1LG1LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_347_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA1RD_0RG1RC_1LA1LE_0RB0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA1LD_0LG1LC_1RA1RE_0LB0LD_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_347_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA1RD_1RG1RC_1LA1LE_0RB0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA1LD_1LG1LC_1RA1RE_0LB0LD_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD0LC_1RA0LD_0LD0RF_1RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD0RC_1LA0RD_0RD0LF_1LG---_0RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD0LC_1RA0LD_0LD0RF_1RG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD0RC_1LA0RD_0RD0LF_1LG---_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_14 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE0LD_1LC0LG_0RA0RB_1LF1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RE0RD_1RC0RG_0LA0LB_1RF1LE_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_15 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RA0LD_1LC0LE_0LG1LA_0RC---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LA0RD_1RC0RE_0RG1RA_0LC---_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_16 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RC1RD_1LA0LE_0LB1LD_0RB1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LC1LD_1RA0RE_0RB1RD_0LB1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_17 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RC1RD_1LA0LE_0LB1LD_0RB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LC1LD_1RA0RE_0RB1RD_0LB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_18 : ~halts (TM_from_str "1RB0LE_1LC1RG_---0LD_1LE0RG_1LF1LG_0RB0LD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_---0RD_1RE0LG_1RF1RG_0LB0RD_0LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_19 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LA0LD_1RE0LA_0LF1LC_---0RA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RA0RD_1LE0RA_0RF1RC_---0LA_1RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_20 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LA1LD_0RA1RG_1LF---_1LC1LF_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RA1RD_0LA1LG_1RF---_1RC1RF_0LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_21 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LA1LD_0RA1RG_1LF---_1LC1LF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RA1RD_0LA1LG_1RF---_1RC1RF_0LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_22 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LA1LD_0RA1RG_1LF---_1LC1LF_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RA1RD_0LA1LG_1RF---_1RC1RF_0LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_23 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LA1LD_0RA1RG_1LF---_1LC1LF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RA1RD_0LA1LG_1RF---_1RC1RF_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_347_24 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD0LC_1RA0LD_0LD0RF_1RF0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RD0RC_1LA0RD_0RD0LF_1LF0LA_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
