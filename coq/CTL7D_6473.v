(* CTL7D_6473.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6473) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6473_00 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LC1RA_0RE---_1LF0RG_0LE1RB_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RC1LA_0LE---_1RF0LG_0RE1LB_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6473_01 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RE0LA_1RG0RF_0RB1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LE0RA_1LG0LF_0LB1RD_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6473_02 : ~halts (TM_from_str "1RB1RE_0RC0RB_0RD1LG_1LE1RF_0LE1RC_0LF1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_0LD1RG_1RE1LF_0RE1LC_0RF1RA_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6473_03 : ~halts (TM_from_str "1RB1RE_1LC0LB_0LD1LB_0RE---_0RF1RE_1RG0RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0RD1RB_0LE---_0LF1LE_1LG0LG_1LA1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6473_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0RF_0LB0LC_0RG---_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0LF_0RB0RC_0LG---_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6473_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LB_0RE0RG_---0RA_1LF1LB_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RD0RB_0LE0LG_---0LA_1RF1RB_0RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6473_06 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RF_1LE0LD_0LA1LG_0RE0LC_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LF_1RE0RD_0RA1RG_0LE0RC_0LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6473_07 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD1LE_1LD0LE_0LE1RA_1LG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1RD1RE_1RD0RE_0RE1LA_1RG---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6473_08 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD1LC_0RE0LD_1RF0RG_1RC1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1RD1RC_0LE0RD_1LF0LG_1LC1LA_---1LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6473_09 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_0RE0LC_0RF1RA_1LB1LD_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE0RD_0LE0RC_0LF1LA_1RB1RD_1LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6473_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_0LE0LC_1RA1LD_0RA---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_0RE0RC_1LA1RD_0LA---_1LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6473_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_0LC1LF_1RB0RC_0RA1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LE0RD_0RC1RF_1LB0LC_0LA1RE_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6473_12 : ~halts (TM_from_str "1RB1RG_1LC1RB_---1LD_1LE0LG_0RF0LA_0LC1RE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_---1RD_1RE0RG_0LF0RA_0RC1LE_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
