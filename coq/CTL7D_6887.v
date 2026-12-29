(* CTL7D_6887.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6887) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_00 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD0RF_1LE---_0LA1LD_1LA0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1LD0LF_1RE---_0RA1RD_1RA0RG_1RG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_01 : ~halts (TM_from_str "1RB1RD_1LB0LC_1RD0RE_0RD1RA_0LE1LF_1LG0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB0RC_1LD0LE_0LD1LA_0RE1RF_1RG0RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6887_02 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RG1RE_0RF0LB_1RD---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LG1LE_0LF0RB_1LD---_0LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_03 : ~halts (TM_from_str "1RB1RD_1LC0LC_---1RA_1LD0RE_---0RF_0RG0LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_---1LA_1RD0LE_---0LF_0LG0RG_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_04 : ~halts (TM_from_str "1RB1RD_1LC0LC_---1RA_1LE0RF_1LE1LA_---0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_---1LA_1RE0LF_1RE1RA_---0LG_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_05 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LG1RA_1LD0RE_---0RF_0RG0LG_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RG1LA_1RD0LE_---0LF_0LG0RG_1RC1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6887_06 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA0LB_0RE1RG_1RF1LC_1RB---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0LA0RB_0LE1LG_1LF1RC_1LB---_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_07 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LC1LD_1RE1RB_1LA0LA_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RC1RD_1LE1LB_1RA0RA_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_08 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RA1RE_1LC1RF_0RG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LA1LE_1RC1LF_0LG1LD_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_09 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RD0LB_0RG0RE_1RF0RB_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LD0RB_0LG0LE_1LF0LB_0LA0RG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6887_10 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LE1LD_1LC0RB_1RB0LB_1RG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RE1RD_1RC0LB_1LB0RB_1LG0LA_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6887_11 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LE1LD_1LC0RB_1RB0LB_1RG0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RE1RD_1RC0LB_1LB0RB_1LG0LA_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_12 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LA_0LG0RE_---0RF_0RC0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RA_0RG0LE_---0LF_0LC0RG_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_13 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_---0RE_1RA0RF_0RC0LC_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_---0LE_1LA0LF_0LC0RC_0RE0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_14 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_0RE0LA_---0RF_0RC0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_0LE0RA_---0LF_0LC0RC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_15 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LC1LA_1RB0RE_---0RF_0RC0LC_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RC1RA_1LB0LE_---0LF_0LC0RC_0RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_16 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LC1LA_1RB0RE_---0RF_0RC0LC_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RC1RA_1LB0LE_---0LF_0LC0RC_0RD1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_17 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD0RE_1LE1RA_1LF1RE_0LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RD0LE_1RE1LA_1RF1LE_0RG0RB_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_18 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LF0RE_---0RF_0RC0LG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RF0LE_---0LF_0LC0RG_1LD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_19 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LG0RE_---0RF_0RC0LG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RG0LE_---0LF_0LC0RG_0RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_20 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_1RE0RE_0LG0RF_0RC0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_1LE0LE_0RG0LF_0LC0RD_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_21 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD1LA_1LC0RE_---0RF_0RC0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RD1RA_1RC0LE_---0LF_0LC0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6887_22 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LE0LD_1LB---_0RF0LA_0RA1RF_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_1RE0RD_1RB---_0LF0RA_0LA1LF_1RC1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_23 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RC1LD_0LB0RE_1LC0RA_0LC1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RF_1LC1RD_0RB0LE_1RC0LA_0RC1RG_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6887_24 : ~halts (TM_from_str "1RB1RE_0RC0LF_0RD0RF_1RE1RG_1LA1LE_0RC0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0LD0LF_1LE1LG_1RA1RE_0LC0RA_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
