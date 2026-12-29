(* CTL7D_6212.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6212) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6212_00 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD1RG_0RE0RD_1RF1LC_1LF1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD1LG_0LE0LD_1LF1RC_1RF1RA_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6212_01 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LE1RB_1LB0RB_1LF0LC_0LG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RE1LB_1RB0LB_1RF0RC_0RG1LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6212_02 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_0RB0RD_1LF1LA_1LG1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_0LB0LD_1RF1RA_1RG1RB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6212_03 : ~halts (TM_from_str "1RB1RD_1LC1RC_0LF1LA_1LF0RE_1LC0RD_1LG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LC_0RF1RA_1RF0LE_1RC0LD_1RG1LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6212_04 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA---_1LD0LE_0LE1RA_0RG0RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_0RA---_1RD0RE_0RE1LA_0LG0LF_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6212_05 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_1LE0LG_0RE1LB_0LE1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1RD1LA_1RE0RG_0LE1RB_0RE1RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6212_06 : ~halts (TM_from_str "1RB1RE_1LC1LD_---0LD_1LA0RA_1LF1RA_1RB0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_---0RD_1RA0LA_1RF1LA_1LB0RG_1RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6212_07 : ~halts (TM_from_str "1RB1RF_0LC0RA_0RD1LB_1RE1LG_1LC1RE_1LE0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_0LD1RB_1LE1RG_1RC1LE_1RE0LE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6212_08 : ~halts (TM_from_str "1RB1RF_0LC0RA_0RD1LB_1RE1LG_1LC1RE_1RE0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_0LD1RB_1LE1RG_1RC1LE_1LE0LE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6212_09 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RE1LD_1LA0LG_1RF1RC_0LF1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_0LE1RD_1RA0RG_1LF1LC_0RF1RB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6212_10 : ~halts (TM_from_str "1RB1RF_1RC0LC_1RD1RB_1LE1LD_0RF0LE_1RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1LD1LB_1RE1RD_0LF0RE_1LA0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6212_11 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RE0LD_0LC1LC_0RE1RF_1RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LE0RD_0RC1RC_0LE1LF_1LA0LA_1LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6212_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_1LA1LF_1LC0RA_---0LE_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RC_1RA1RF_1RC0LA_---0RE_0LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
