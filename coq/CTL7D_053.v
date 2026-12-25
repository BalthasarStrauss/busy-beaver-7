(* CTL7D_053.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 53) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RE_1RC1LG_1LF0RA_1RA1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LE_1LC1RG_1RF0LA_1LA1RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LF_1LD1RA_1RA0LA_1LF0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RF_1RD1LA_1LA0RA_1RF0RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LF_1LD1RA_1RA0LA_1LG1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RF_1RD1LA_1LA0RA_1RG1RB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD---_1LE0RA_1RF1LD_0LA0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD---_1RE0LA_1LF1RD_0RA0LG_1RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_053_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA0LD_1LD0LB_1RG1LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD---_1RA0RD_1RD0RB_1LG1RF_0LA0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_053_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LG_1RE1LD_---1RF_1LC0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RG_1LE1RD_---1LF_1RC0LD_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RE_0LA0RD_0RF0RC_1LD0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD1LE_0RA0LD_0LF0LC_1RD0LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RF_1RE0LA_1LA1LD_1RG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD1LF_1LE0RA_1RA1RD_1LG---_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LC1RD_1RF0LA_1LD0LA_1RA0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RC1LD_1LF0RA_1RD0RA_1LA0LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RA_1LA---_0LF0LA_0RA0LD_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LA_1RA---_0RF0RA_0LA0RD_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RE_1LA---_0LF0LA_0RA0LD_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LE_1RA---_0RF0RA_0LA0RD_0LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RE_1LA---_0LF0LE_0RA0LD_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LE_1RA---_0RF0RE_0LA0RD_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_0LA0RC_1RF0LD_0LB1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LE_0RA0LC_1LF0RD_0RB1LA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_13 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RF_0LE0RA_1LB1LD_0RG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LF_0RE0LA_1RB1RD_0LG---_0LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_053_14 : ~halts (TM_from_str "1RB0LE_0RC1LC_0RD0LA_1RE1RG_1LA1RF_0RE1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_0LD0RA_1LE1LG_1RA1LF_0LE1LA_0RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_15 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_16 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RF_1LE0LE_1RB0LD_1RG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD1LF_1RE0RE_1LB0RD_1LG0LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_17 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LA0RD_1RG1RE_0LF1LE_1LB0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RA0LD_1LG1LE_0RF1RE_1RB0RA_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_18 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LA1RG_1RF0LA_1LD0LA_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RA1LG_1LF0RA_1RD0RA_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_19 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_1RA0RG_---0LF_0RB1LG_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RB1LC_1LA0LG_---0RF_0LB1RG_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_20 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RF_1LA0LD_1LD1LB_0RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD1LF_1RA0RD_1RD1RB_0LG1LC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_21 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RB_1RE1LA_1LD0RG_1RB0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LB_1LE1RA_1RD0LG_1LB0LA_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_22 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RA_1LA---_0LF0LA_0RA0LD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LA_1RA---_0RF0RA_0LA0RD_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_23 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RE_1LA---_0LF0LE_0RA0LD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LE_1RA---_0RF0RE_0LA0RD_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_24 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RA_0LA1LE_1RA0LF_0LD0RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD1LA_0RA1RE_1LA0RF_0RD0LB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
