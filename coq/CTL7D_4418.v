(* CTL7D_4418.v — 15 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4418) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4418_00 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0RC_1LE1RD_1LF0LA_1RB1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD0LC_1RE1LD_1RF0RA_1LB1LA_---1RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_01 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RF_0RB0LE_0LA1LE_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0LF_0LB0RE_0RA1RE_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4418_02 : ~halts (TM_from_str "1RB1LG_1RC1LA_0RD0RC_1LE1RD_0LF0LA_0LA1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_0LD0LC_1RE1LD_0RF0RA_0RA1LA_---0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_03 : ~halts (TM_from_str "1RB1RA_0LC0LG_0LD0RD_0RE1LG_1RF---_0RB1RF_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RG_0RD0LD_0LE1RG_1LF---_0LB1LF_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4418_04 : ~halts (TM_from_str "1RB1RA_1LC0RD_---1LD_1RB1LE_0LF1LG_1LA1LE_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_---1RD_1LB1RE_0RF1RG_1RA1RE_1RB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_05 : ~halts (TM_from_str "1RB1RC_1LA0LE_1LG1RD_1LB0RC_0LE1LF_0LA0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1RG1LD_1RB0LC_0RE1RF_0RA0RF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_06 : ~halts (TM_from_str "1RB1RD_0LC---_0RD1RC_1LE1RA_0LA1LF_0RC0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0LD1LC_1RE1LA_0RA1RF_0LC0RG_1LD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_07 : ~halts (TM_from_str "1RB1RE_0LC0RA_0RE1LD_0LE1LG_1RA0LF_0RA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_0LE1RD_0RE1RG_1LA0RF_0LA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_08 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LD1LC_1LE0RA_1RF1LG_---0RD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1RD1RC_1RE0LA_1LF1RG_---0LD_1LC0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_0LB1LG_1RC0RA_1RB---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA0RD_0RB1RG_1LC0LA_1LB---_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_10 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RF0LC_---0RC_1RG1RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD1LA_0LF0RC_---0LC_1LG1LG_1RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_11 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD---_0RB1LF_0LF1LD_1RG1LE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD---_0LB1RF_0RF1RD_1LG1RE_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_12 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD---_1LB1RG_0LA0LE_1RF0LB_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD---_1RB1LG_0RA0RE_1LF0RB_0LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_13 : ~halts (TM_from_str "1RB1RG_0LC1LA_0RD1LB_0RE1RF_0LF1RD_1RA0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RA_0LD1RB_0LE1LF_0RF1LD_1LA0RE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4418_14 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LC1LD_1LE0LD_1LA1RF_0LA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RC1RD_1RE0RD_1RA1LF_0RA---_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
