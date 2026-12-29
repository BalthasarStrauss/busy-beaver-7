(* CTL7D_6918.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6918) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6918_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD1LB_1RA0LF_0RA0LE_1LC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD1RB_1LA0RF_0LA0RE_1RC0LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6918_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1RC_0LE1LD_1RA0LF_1RE1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD1LC_0RE1RD_1LA0RF_1LE1RA_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6918_02 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LA0LD_1RD1RE_0LB0RF_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0RA0RD_1LD1LE_0RB0LF_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6918_03 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_1LC1RE_0RF1RG_---1LG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_1RC1LE_0LF1LG_---1RG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6918_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD1RB_0RF0LE_0RF0LC_0RA0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD1LB_0LF0RE_0LF0RC_0LA0LE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6918_05 : ~halts (TM_from_str "1RB1RG_1LC1LC_1LD0LB_0RE1LB_0RF1RE_0RA1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_1RD0RB_0LE1RB_0LF1LE_0LA1LF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6918_06 : ~halts (TM_from_str "1RB1RG_1LC1LC_1LD0LB_0RE1LB_0RF1RE_0RA1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_1RD0RB_0LE1RB_0LF1LE_0LA1LF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6918_07 : ~halts (TM_from_str "1RB1RG_1LC1RA_---0LD_1RA1LE_1LF1RF_0RB1LC_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_---0RD_1LA1RE_1RF1LF_0LB1RC_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6918_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RF0LD_1LE0LC_0LC0LD_1RA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LF0RD_1RE0RC_0RC0RD_1LA0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6918_09 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE0LD_1LB0RA_0RB---_1LD0LD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RE0RD_1RB0LA_0LB---_1RD0RD_0LD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6918_10 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RA_1RE0RF_1LB1LF_1LB0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD1LA_1LE0LF_1RB1RF_1RB0RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6918_11 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RA_1LA0LE_0RG1LF_0LC1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1LA_1RA0RE_0LG1RF_0RC1LD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6918_12 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0RC_1RE1RF_1LB1LE_---1LA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD0LC_1LE1LF_1RB1RE_---1RA_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6918_13 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0LB_0RA1LE_1LD1LC_0RE1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_0RD0RB_0LA1RE_1RD1RC_0LE1LD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
