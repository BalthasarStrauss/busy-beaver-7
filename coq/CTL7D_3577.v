(* CTL7D_3577.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3577) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_00 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LB1LD_1RE---_0RC0RF_1LG1RE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RB1RD_1LE---_0LC0LF_1RG1LE_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3577_01 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_1LE0LB_0LA1LD_---1RG_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LF_1RE0RB_0RA1RD_---1LG_0RB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_02 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RD_1LE0LE_1RF0LD_0RA0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD0LD_1RE0RE_1LF0RD_0LA0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_03 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RC_1LE1RF_0LF---_0RA0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0LC_1RE1LF_0RF---_0LA0RG_1RC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_04 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1LF_1RE1LA_1LF1RB_---1LC_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1RF_1LE1RA_1RF1LB_---1RC_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3577_05 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1LF_0LD1LE_1LA1LG_0RB0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1RF_0RD1RE_1RA1RG_0LB0RA_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_06 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LC1LD_0RE0LF_1RG1RD_1RB1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RC1RD_0LE0RF_1LG1LD_1LB1RF_---1RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_07 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1RA_0LE---_0LF0RC_1LA0LF_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1LA_0RE---_0RF0LC_1RA0RF_0RD0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_08 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD1LC_0RE1RA_1RF0RB_1RG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD1RC_0LE1LA_1LF0LB_1LG---_0RC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_09 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD0LA_1LE0RF_0LA0LD_1LD0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1LD0RA_1RE0LF_0RA0RD_1RD0LB_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_10 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD---_1LB---_1LE0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_0RD---_1RB---_1RE0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_11 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD---_1LD0LE_1RA0LA_1RG1LG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD---_1RD0RE_1LA0RA_1LG1RG_1LB1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_12 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD0LD_1RE0RC_0RF---_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LD0RD_1LE0LC_0LF---_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3577_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LF1RD_1LA1LE_---1LA_1RA0LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RF1LD_1RA1RE_---1RA_1LA0RF_1RD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_14 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RE0LD_1RA1LF_1LD1RD_0LA0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0LE0RD_1LA1RF_1RD1LD_0RA0LC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_15 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LC_1RF0LE_---1LA_1RG0RA_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RC_1LF0RE_---1RA_1LG0LA_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_16 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RE1LD_0LC1RF_1RB---_1RC0LA_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LE1RD_0RC1LF_1LB---_1LC0RA_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_17 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RA0RB_1LE0LC_0LF---_0RA1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LA0LB_1RE0RC_0RF---_0LA1RG_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_18 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD0LB_1LE0RC_1LA0RE_0LA1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1LD0RB_1RE0LC_1RA0LE_0RA1RF_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_19 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LA0LD_1RE1LD_0LF0RB_0RE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RA0RD_1LE1RD_0RF0LB_0LE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_20 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RD1LA_---1RE_1RF1LC_1LC0RE_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LD1RA_---1LE_1LF1RC_1RC0LE_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_21 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1RD_0RC1LB_0RF0LF_1LG1RF_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---1LD_0LC1RB_0LF0RF_1RG1LF_1RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_22 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA1LD_0RE1LC_1RA1LF_1RE0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RA1RD_0LE1RC_1LA1RF_1LE0RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_23 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD1RD_1RB0LB_1RF---_1LG0RC_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD1LD_1LB0RB_1LF---_1RG0LC_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3577_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RA1LD_1LE0LD_0RB0LA_0RF1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LA1RD_1RE0RD_0LB0RA_0LF1LC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
