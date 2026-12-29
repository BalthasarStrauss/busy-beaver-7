(* CTL7D_6825.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6825) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6825_00 : ~halts (TM_from_str "1RB1RG_0RC0LF_0LD0RD_1LE0RF_1LD1LA_---1RA_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_0RD0LD_1RE0LF_1RD1RA_---1LA_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6825_01 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RC_1RE0LE_1RF1LE_---1RA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1LC_1LE0RE_1LF1RE_---1LA_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6825_02 : ~halts (TM_from_str "1RB1RG_0RC1LC_1LD0LD_0LE1RE_1RF0LB_1RA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1RD0RD_0RE1LE_1LF0RB_1LA0LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6825_03 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_1LB0LF_---0LD_1LC0LB_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LA_1RB0RF_---0RD_1RC0RB_0LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6825_04 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RF1LA_1RA0LE_1RC1RB_0RA---_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0LF1RA_1LA0RE_1LC1LB_0LA---_0LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6825_05 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RD0LB_---1RA_1LC1RF_1LF0RD_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LD0RB_---1LA_1RC1LF_1RF0LD_0LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6825_06 : ~halts (TM_from_str "1RB1RG_1LC0LF_1LA0RD_0RA1RE_1LB0RC_0LE1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1RA0LD_0LA1LE_1RB0LC_0RE1LB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6825_07 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_1LA0LD_0RB0RF_1LB1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LE0RD_1RA0RD_0LB0LF_1RB1LA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6825_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_---0LD_0RE0LB_1LF1LE_1RA0LE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---0RD_0LE0RB_1RF1RE_1LA0RE_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6825_09 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0RD_---1LB_0RF0LG_1RA1RA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE0LD_---1RB_0LF0RG_1LA1LA_0RD0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6825_10 : ~halts (TM_from_str "1RB1RG_1RC0LA_0RD0RB_1LE0RF_0LF1RC_1RG0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_0LD0LB_1RE0LF_0RF1LC_1LG0RE_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6825_11 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0RE_1LE0LB_1LF0LE_1RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1LD0LE_1RE0RB_1RF0RE_1LB0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6825_12 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0RF_1LE0LB_1RB0LF_1LE0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1LD0LF_1RE0RB_1LB0RF_1RE0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6825_13 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LA_1RF0LB_0LD0RC_1RA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0RA_1LF0RB_0RD0LC_1LA0LE_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
