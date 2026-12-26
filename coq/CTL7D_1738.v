(* CTL7D_1738.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1738) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1738_00 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0RG_1RF0LE_0LB1LB_0RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0LG_1LF0RE_0RB1RB_0LA0LD_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_01 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB1LA_0LF1LC_---0RF_1RG0LC_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB1RA_0RF1RC_---0LF_1LG0RC_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1738_02 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB1RG_1RF0LE_0LB1LB_0RA0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB1LG_1LF0RE_0RB1RB_0LA0LD_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_03 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0LF_1LB1LE_1RF0LB_---0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0RF_1RB1RE_1LF0RB_---0LG_1LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_04 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0LG_1LB1LE_1RF0LB_---0RD_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0RG_1RB1RE_1LF0RB_---0LD_1LA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_05 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0RD_1LB1LE_1RF0LB_---0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0LD_1RB1RE_1LF0RB_---0LG_1LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_06 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0RG_1LB1LE_0RF0LB_---0LA_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0LG_1RB1RE_0LF0RB_---0RA_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_07 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0RG_1LB1LE_0RF0LB_---0RB_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0LG_1RB1RE_0LF0RB_---0LB_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_08 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0RG_1LB1LE_0RF0LB_---1LB_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0LG_1RB1RE_0LF0RB_---1RB_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_09 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0RG_1LB1LE_1RF0LB_---0RG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0LG_1RB1RE_1LF0RB_---0LG_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_10 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0RG_1LB1LE_1RF0LB_---1LC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0LG_1RB1RE_1LF0RB_---1RC_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_11 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD1LF_1LB1LE_1RF0LB_---0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD1RF_1RB1RE_1LF0RB_---0LG_1LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_12 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD1RF_1LB1LE_1RF0LB_---0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD1LF_1RB1RE_1LF0RB_---0LG_1LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_13 : ~halts (TM_from_str "1RB1RE_1RC1LD_1RD1LF_0LB0RA_1LB0LF_0LG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1LD1RF_0RB0LA_1RB0RF_0RG1RC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_14 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD---_1RE1RF_0LF0LB_1RD0RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_0LD---_1LE1LF_0RF0RB_1LD0LG_1RE0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_15 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD1LC_0LF1LB_0LD0RG_1RA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1RD1RC_0RF1RB_0RD0LG_1LA0RC_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1738_16 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD1RF_0LG0LA_0LB0LD_0RC0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1RD1LF_0RG0RA_0RB0RD_0LC0LB_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_17 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD0LA_1RE---_1RF0LG_1LB0RB_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1LD0RA_1LE---_1LF0RG_1RB0LB_0RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1738_18 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD0RA_1LE1RC_0RG0LF_1LC1LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1LD0LA_1RE1LC_0LG0RF_1RC1RF_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_19 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD0RD_0LE0LF_1RG0LB_---1RE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1LD0LD_0RE0RF_1LG0RB_---1LE_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_20 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD1RG_0LE0LA_1RF0LB_0LC0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1LD1LG_0RE0RA_1LF0RB_0RC0LA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_21 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD1RG_0LE0LA_1RF0LB_1LB0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1LD1LG_0RE0RA_1LF0RB_1RB0LA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_22 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD1RG_0LE0LA_1RF0LB_1LB0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1LD1LG_0RE0RA_1LF0RB_1RB0LA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_23 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD1RG_0LE1RF_1RF0LB_1LB0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1LD1LG_0RE1LF_1LF0RB_1RB0LA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1738_24 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0LA_0LE1LD_1RB0LB_0LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0RA_0RE1RD_1LB0RB_0RG0LA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
