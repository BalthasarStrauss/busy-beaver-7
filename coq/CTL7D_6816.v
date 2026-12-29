(* CTL7D_6816.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6816) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_00 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0LA_1RE1RB_0LF---_1RA1LC_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD0RA_1LE1LB_0RF---_1LA1RC_0RF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LE_---0RD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RE_---0LD_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_02 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0LA_---1RE_1RF0LC_0RG0RF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA0RA_---1LE_1LF0RC_0LG0LF_1RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LA_1LC1RD_---1RF_1RG0LC_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD0RA_1RC1LD_---1LF_1LG0RC_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_04 : ~halts (TM_from_str "1RB1LB_0LC0LE_0RG1RD_1LE---_1RC1LF_1RA0LB_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RE_0LG1LD_1RE---_1LC1RF_1LA0RB_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6816_05 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LE0RD_1LB---_1RF0LG_1RD0RE_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_1RE0LD_1RB---_1LF0RG_1LD0LE_0LA1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_06 : ~halts (TM_from_str "1RB1LB_0RC0LC_1RD1RE_1RE---_1LF1RG_1LB1LE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RC_1LD1LE_1LE---_1RF1LG_1RB1RE_0LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_07 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LA1RE_1RC0LD_0RC1RF_0RG---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LD_1RA1LE_1LC0RD_0LC1LF_0LG---_0RC0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_08 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD0LF_0RE0RF_1LF1RB_1LC0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_1LD0RF_0LE0LF_1RF1LB_1RC0RA_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_09 : ~halts (TM_from_str "1RB1LB_1LA0LC_1LE1LD_0RE1RF_1RD1RA_0RG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_1RE1RD_0LE1LF_1LD1LA_0LG0LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_10 : ~halts (TM_from_str "1RB1LB_1LB0LC_0LD1LC_1RE---_1RF0RE_1RG0LA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB0RC_0RD1RC_1LE---_1LF0LE_1LG0RA_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_11 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RF0LD_0RE1LD_1LC0LA_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1LF0RD_0LE1RD_1RC0RA_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_12 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LA0LD_1LB1RG_1RF1RB_---0RG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RA0RD_1RB1LG_1LF1LB_---0LG_0RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_13 : ~halts (TM_from_str "1RB1LB_1RC0LF_0LD0LG_1LE1LD_1RF0LC_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0RD0RG_1RE1RD_1LF0RC_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_14 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD0RF_1LD1LE_1RA0RA_---0RG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LB_1RD0LF_1RD1RE_1LA0LA_---0LG_0LD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_15 : ~halts (TM_from_str "1RB1LC_0LA0LE_1LD0LC_1RB1RG_1LB0RF_1RD---_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RE_1RD0RC_1LB1LG_1RB0LF_1LD---_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_16 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD1RG_1LA0LE_1RC1LA_0RC---_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD1LG_1RA0RE_1LC1RA_0LC---_0LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_17 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD---_0RE0RD_1LF1RF_1LA0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD---_0LE0LD_1RF1LF_1RA0RG_1RB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_18 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0RE_1RA1LF_1LG1RC_0LE0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD0LE_1LA1RF_1RG1LC_0RE0RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_19 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD1RG_1LA0LE_1RC1LA_0RC---_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1LD1LG_1RA0RE_1LC1RA_0LC---_0LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_20 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RD_1LA0LF_1LF0RE_1RG---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD0LD_1RA0RF_1RF0LE_1LG---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6816_21 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LD_1LA1RD_0LC0RF_0RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RD_1RA1LD_0RC0LF_0LG0LB_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6816_22 : ~halts (TM_from_str "1RB1LC_1LB0RA_0RD0LF_---1RE_1RF1RA_1LA0LG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0LA_0LD0RF_---1LE_1LF1LA_1RA0RG_0RD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_23 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD0RF_1LD0LE_1RA1RE_---0RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD0LF_1RD0RE_1LA1LE_---0LG_0LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6816_24 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD1LA_0LA0LE_1LC1RF_0RG0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD1RA_0RA0RE_1RC1LF_0LG0LB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
