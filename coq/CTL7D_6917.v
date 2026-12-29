(* CTL7D_6917.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6917) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LB_0RE0LA_0RA1RA_1RD0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RB_0LE0RA_0LA1LA_1LD0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_01 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD0LB_0RG1RE_0RA1RF_0LD1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD0RB_0LG1LE_0LA1LF_0RD1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_02 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LB0LD_1LE1LA_1LF0LF_0RB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RB0RD_1RE1RA_1RF0RF_0LB0RG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_03 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_0LC1LE_0RB0RC_0RG---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LA0RD_0RC1RE_0LB0LC_0LG---_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE0LD_1LC1LD_0RG1RF_0RA1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LE0RD_1RC1RD_0LG1LF_0LA1LB_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_05 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE0LD_1LC1LD_---1RF_0RA1RB_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LE0RD_1RC1RD_---1LF_0LA1LB_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_06 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1LE1RD_1RA0LC_0RE1RG_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_1RE1LD_1LA0RC_0LE1LG_0LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6917_07 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RA_0RE1RG_1LF1LB_0LB1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LA_0LE1LG_1RF1RB_0RB1LA_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_08 : ~halts (TM_from_str "1RB1RF_1RC0RE_1RD---_0LE1LD_0RA1LD_0RA1RG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1LD---_0RE1RD_0LA1RD_0LA1LG_1LE0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_09 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0LE_0RA1LC_1RD0LC_1LE---_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_0RD0RE_0LA1RC_1LD0RC_1RE---_0LC0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_10 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RF_1RE0RE_1LE0LA_1RB0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_0RD0LF_1LE0LE_1RE0RA_1LB0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_11 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0LA_1LE0LE_0LF0LD_0RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0RA_1RE0RE_0RF0RD_0LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_12 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD1LC_---1LE_0LG1LA_0RB0LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD1RC_---1RE_0RG1RA_0LB0RD_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_13 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0LG_1LE1LD_1RA0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0RG_1RE1RD_1LA0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_14 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0LG_1LE1LD_1RA0LC_1LB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0RG_1RE1RD_1LA0RC_1RB1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_15 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD1RA_1LE---_1LA1LF_1RA0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD1LA_1RE---_1RA1RF_1LA0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_16 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LE_1RA0LC_0RD0RG_1RA---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RE_1LA0RC_0LD0LG_1LA---_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6917_17 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD1LF_1LE1LF_0LF0LE_1LC0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1LD1RF_1RE1RF_0RF0RE_1RC0RB_0LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_18 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_0RA0RB_1RF0RD_1RB0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_0RD1RC_0LA0LB_1LF0LD_1LB0RE_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6917_19 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0LA_1RE0LB_1LF0LC_1LA0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_0LD0RA_1LE0RB_1RF0RC_1RA0RE_---1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_20 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0RD_0LE1RC_0RF1LE_1RB1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0LD_0RE1LC_0LF1RE_1LB1RD_---0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6917_21 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_1LB0LF_---0LD_1LC1LD_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LA_1RB0RF_---0RD_1RC1RD_0LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6917_22 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1LG_1LB0LF_---0LD_1LC1LD_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1RG_1RB0RF_---0RD_1RC1RD_0LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_23 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LD1RD_1RE0LB_1RC0RF_1RA1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RD1LD_1LE0RB_1LC0LF_1LA1LA_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6917_24 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_0LE0RA_1LB---_0RA1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF0RD_0RE0LA_1RB---_0LA1RF_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
