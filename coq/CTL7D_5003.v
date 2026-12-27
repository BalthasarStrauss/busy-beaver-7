(* CTL7D_5003.v — 15 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5003) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_00 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LC_1LE1RA_0LF1LE_1RF0RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LD0RC_1RE1LA_0RF1RE_1LF0LB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_01 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE1LD_0LB1LE_1LA0RC_0RE---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE1RD_0RB1RE_1RA0LC_0LE---_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5003_02 : ~halts (TM_from_str "1RB1RG_1LC1RG_1LD0LC_0LE0LA_0RF---_1RG0RA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LG_1RD0RC_0RE0RA_0LF---_1LG0LA_0RF1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1LC_0LF0LE_0RB0LB_1RF1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1RC_0RF0RE_0LB0RB_1LF1LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RA_1RE1LG_1LB0LF_1RF1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD1LA_1LE1RG_1RB0RF_1LF1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_05 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LC1LD_1RE0LE_1RF0LB_1RE0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RC1RD_1LE0RE_1LF0RB_1LE0LA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_06 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RA_1LE1RB_1RB0LF_1RG1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LA_1RE1LB_1LB0RF_1LG1RE_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RG_---1LE_1RB0LF_1LE0LE_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LG_---1RE_1LB0RF_1RE0RE_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_08 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RB_---0LE_1LG1LF_1LB0LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD0LB_---0RE_1RG1RF_1RB0RE_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_09 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD1RE_1RE1LD_0RA1LF_---0LD_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD1LE_1LE1RD_0LA1RF_---0RD_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_10 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_---0LE_0LF0LF_1LB1LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD0LA_---0RE_0RF0RF_1RB1RG_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_11 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD1LA_---0LE_0LF0LF_1LB1LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD1RA_---0RE_0RF0RF_1RB1RG_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5003_12 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0RF_1LE0RA_1LC0LE_0RE0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD0LF_1RE0LA_1RC0RE_0LE0RA_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_13 : ~halts (TM_from_str "1RB1RG_1RC1LG_1RD---_1LE1RB_0LF0LE_1LA1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RG_1LD---_1RE1LB_0RF0RE_1RA1RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5003_14 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1LB_0RE0LC_1RA0LF_1RG1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1RB_0LE0RC_1LA0RF_1LG1RC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
