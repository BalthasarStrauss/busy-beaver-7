(* CTL7D_5710.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5710) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_00 : ~halts (TM_from_str "1RB---_0LC0LA_1LE1RD_1LE0RG_1LG1LF_1RC0RC_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RA_1RE1LD_1RE0LG_1RG1RF_1LC0LC_1RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_01 : ~halts (TM_from_str "1RB---_0LC0LE_0RD0LB_1RE0RA_1RF1LC_1RG0RF_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LD0RB_1LE0LA_1LF1RC_1LG0LF_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LG0LD_1RE0LF_1LD0RG_0RE1RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RG0RD_1LE0RF_1RD0LG_0LE1LA_1RB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_03 : ~halts (TM_from_str "1RB---_0LC0RF_0LC1RD_0RE0RG_1LB1LA_1RE0RD_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RC1LD_0LE0LG_1RB1RA_1LE0LD_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_04 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1LD_0LB1LC_0RA1LD_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE1RD_0RB1RC_0LA1RD_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_05 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0RE1LB_---0RA_0RG1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0LE1RB_---0LA_0LG1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_06 : ~halts (TM_from_str "1RB---_0LC1LD_1LB1LA_0LG0RE_0RC1RF_1LC0RF_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1RB1RA_0RG0LE_0LC1LF_1RC0LF_1LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_07 : ~halts (TM_from_str "1RB---_0LC1RE_0RF1LD_1LE0LB_1LC0RG_0RA1RF_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LF1RD_1RE0RB_1RC0LG_0LA1LF_0RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_08 : ~halts (TM_from_str "1RB---_0RC---_1LD0RD_0LE1RE_0RG0LF_1LE1LD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC---_1RD0LD_0RE1LE_0LG0RF_1RE1RD_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_09 : ~halts (TM_from_str "1RB---_0RC0LA_1LB0RD_1LE0RF_1LC1LG_0RG1RF_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RB0LD_1RE0LF_1RC1RG_0LG1LF_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5710_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RG_0LG1LE_0RF1LF_0RD0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LG_0RG1RE_0LF1RF_0LD0LG_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_11 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0RG_1LE1RC_1LF0LA_1LB0LD_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0LG_1RE1LC_1RF0RA_1RB0RD_1RD0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_12 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LC_1LE---_0LE1RA_1LF1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RC_1RE---_0RE1LA_1RF1RG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5710_13 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RA_0RE1LG_1RF1RE_0LD0LC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LA_0LE1RG_1LF1LE_0RD0RC_1RD0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_14 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RC_1LE0RG_0RA1LF_1RE1LB_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LC_1RE0LG_0LA1RF_1LE1RB_0RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_15 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0LC_1LE0LG_0RF1LC_1RA1RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1RD0RC_1RE0RG_0LF1RC_1LA1LG_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_16 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RG_0LE0LG_0RF0LD_0RA1LC_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LG_0RE0RG_0LF0RD_0LA1RC_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_17 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RA_1LE0RD_0LF1LC_1LF0LC_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LA_1RE0LD_0RF1RC_1RF0RC_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5710_18 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0RA_0LE1RB_1LD1RF_1RE0LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD0LA_0RE1LB_1RD1LF_1LE0RG_1LC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_19 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RA_0LE0LG_1LF0LD_0RF0RB_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LA_0RE0RG_1RF0RD_0LF0LB_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_20 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RC_1LE0RF_0LD1LF_1LA1LG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LC_1RE0LF_0RD1RF_1RA1RG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_21 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LG_0LE---_0RA0LF_1LB0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0RG_0RE---_0LA0RF_1RB0RC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_22 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LF_1RE0LC_1LF1LC_0RG0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RF_1LE0RC_1RF1RC_0LG0RE_1LB0LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_23 : ~halts (TM_from_str "1RB---_1LB1RC_1RB0LD_0LG1LE_1LA1LF_0RC1LC_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LB0RD_0RG1RE_1RA1RF_0LC1RC_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5710_24 : ~halts (TM_from_str "1RB---_1LC0LD_0LG1RD_1LE1RD_0RB0RF_0RG0RE_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RG1LD_1RE1LD_0LB0LF_0LG0LE_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
