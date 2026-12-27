(* CTL7D_4766.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4766) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_00 : ~halts (TM_from_str "1RB1LF_1LC0LB_1LE1LD_0LB1LC_1RA1RF_0RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1RE1RD_0RB1RC_1LA1LF_0LG0LE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4766_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LF_1LA1RD_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RF_1RA1LD_1LB1RG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4766_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LF_1LB1RD_1RB1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RF_1RB1LD_1LB1RG_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_03 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0RD_0LE1LD_0LF0LF_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0LD_0RE1RD_0RF0RF_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_04 : ~halts (TM_from_str "1RB1LF_1LC1LB_0LD0LD_1RE0LB_0RF1RD_1LG0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_0RD0RD_1LE0RB_0LF1LD_1RG0LD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4766_05 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LD_1LA0RE_0RC1RC_1LG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RD_1RA0LE_0LC1LC_1RG0LB_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4766_06 : ~halts (TM_from_str "1RB1LF_1LC1LF_1LD0LC_1RE0LA_1LF1RD_1RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RF_1RD0RC_1LE0RA_1RF1LD_1LF1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_07 : ~halts (TM_from_str "1RB1LF_1LC1RF_1RE1LD_0LB1LE_0LG0RC_1RA0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1LE1RD_0RB1RE_0RG0LC_1LA0LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_08 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RF_1LE0RE_0LA1LA_1LA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0LD0LF_1RE0LE_0RA1RA_1RA1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RA_1RE0LE_1LF1RF_0LD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LA_1LE0RE_1RF1LF_0RD0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4766_10 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD---_0RE1RD_1LF0RG_1LA0LB_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RF_1LD---_0LE1LD_1RF0LG_1RA0RB_1LB0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_11 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0LF_1RE1RB_1LF---_1LB1LA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD0RF_1LE1LB_1RF---_1RB1RA_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_12 : ~halts (TM_from_str "1RB1LG_0LC---_0RE1RD_0RC0RB_1RF0LG_1LA1RE_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_0LE1LD_0LC0LB_1LF0RG_1RA1LE_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4766_13 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1LE---_1LF0LD_1RA0LA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LB_0LA1RD_1RE---_1RF0RD_1LA0RA_1RB0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_14 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0RD_1LE---_0LB1LC_0RA1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA0LD_1RE---_0RB1RC_0LA1LG_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_15 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD1LC_0LE0LA_1RA1RF_0LD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD1RC_0RE0RA_1LA1LF_0RD0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_16 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD1LC_0LE1RA_1RA0LA_---0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD1RC_0RE1LA_1LA0RA_---0LA_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_17 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LB1LA_1LE1RE_0LA1RF_1LC0RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1RB1RA_1RE1LE_0RA1LF_1RC0LF_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_18 : ~halts (TM_from_str "1RB1LG_0LC1RF_---1LD_1LE0RA_1LA0LE_0RA0RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_---1RD_1RE0LA_1RA0RE_0LA0LG_1LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_19 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RB_1LE0LB_---1LA_1RD0LE_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LB_1RE0RB_---1RA_1LD0RE_0RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_20 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LF0RD_1LC1RE_0RD1RC_1LA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RF0LD_1RC1LE_0LD1LC_1RA0RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_21 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RE1LD_1LC0LA_0RB0RF_---0LC_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1LE1RD_1RC0RA_0LB0LF_---0RC_0RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4766_22 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1RE---_0LF1RF_0RB0LE_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1LE---_0RF1LF_0LB0RE_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_23 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE1LD_0LB0RA_1LA0RC_1RA---_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LE1RD_0RB0LA_1RA0LC_1LA---_1RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4766_24 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_1RF1LE_1RB0LD_1LC1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_1LF1RE_1LB0RD_1RC1RC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
