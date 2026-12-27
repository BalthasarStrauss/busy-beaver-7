(* CTL7D_5945.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5945) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD1LC_1RE1RF_0RF1LE_1RA0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD1RC_1LE1LF_0LF1RE_1LA0RE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RD1LB_1RB0RE_---1RA_0LF1RD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LD1RB_1LB0LE_---1LA_0RF1LD_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_02 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0LD_0RB0RG_1RA0LB_---0RE_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0RD_0LB0LG_1LA0RB_---0LE_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_03 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LF0LD_1RE1LG_0RA---_1RB0RD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RF0RD_1LE1RG_0LA---_1LB0LD_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_04 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LG0LD_1RE1LF_0RA---_0LB0LC_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RG0RD_1LE1RF_0LA---_0RB0RC_0RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_05 : ~halts (TM_from_str "1RB1RF_1RC0LD_0RD0RG_1LE1LA_0RA---_1LD0RB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_0LD0LG_1RE1RA_0LA---_1RD0LB_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_06 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RD_1LE1LC_0RB0LD_0RG1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LD_1RE1RC_0LB0RD_0LG1LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5945_07 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LC1LA_1RF0LE_1RA0LD_1LE---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RC1RA_1LF0RE_1LA0RD_1RE---_0LB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_08 : ~halts (TM_from_str "1RB1RG_0RC1LB_1LD1RA_1RE0LE_1LA1LF_---0LD_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_1RD1LA_1LE0RE_1RA1RF_---0RD_1LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_09 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LF0LD_1LE0RF_0RD---_0RA1LB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RF0RD_1RE0LF_0LD---_0LA1RB_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_10 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LD0LB_0RE1LB_0RF1RF_0RA1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RD0RB_0LE1RB_0LF1LF_0LA1LE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1RC0LE_0LF1LD_0RG0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_1LC0RE_0RF1RD_0LG0LD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_12 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RD1LC_---1RE_1RA0LF_0RE1LF_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1LD1RC_---1LE_1LA0RF_0LE1RF_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_13 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LA0LD_1LB---_0LB0RF_0RA1RF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1RA0RD_1RB---_0RB0LF_0LA1LF_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_14 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RE0LD_1LB1LC_1LB1LF_---0RA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LE0RD_1RB1RC_1RB1RF_---0LA_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5945_15 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RF_0RF0LE_1LC1LA_---0RA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD1LF_0LF0RE_1RC1RA_---0LA_0LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
