(* CTL7D_2324.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2324) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_00 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD0LF_0LE---_1RA1LC_1LG0LE_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RD0RF_0RE---_1LA1RC_1RG0RE_0RB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_01 : ~halts (TM_from_str "1RB0RB_1LA1LC_1RA1LD_---1LE_0LF0LC_1RG0LE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_1LA1RD_---1RE_0RF0RC_1LG0RE_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_02 : ~halts (TM_from_str "1RB0RB_1LC0RC_0RG1LD_0LE1LF_1RA1LD_0RG1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_0LG1RD_0RE1RF_1LA1RD_0LG1RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_03 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RF0LD_1LE0LF_1LB0LD_0RG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LF0RD_1RE0RF_1RB0RD_0LG1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_04 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LA0RD_0LE1LD_1RF0LF_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RA0LD_0RE1RD_1LF0RF_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_05 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD0LC_0LE0LB_0RF0LG_1RA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD0RC_0RE0RB_0LF0RG_1LA0RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_06 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LG1RD_0RB1LE_---0LF_1RD0LD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RG1LD_0LB1RE_---0RF_1LD0RD_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_07 : ~halts (TM_from_str "1RB0RB_1LC1LB_1LD1LA_1RE0LB_---0RF_1LF0RG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_1RD1RA_1LE0RB_---0LF_1RF0LG_1LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_08 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RE0LD_1LE1LG_1LF0LB_0RA---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LE0RD_1RE1RG_1RF0RB_0LA---_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_09 : ~halts (TM_from_str "1RB0RB_1LC1RC_0RG0LD_0LE1LB_1LF0LA_0RB---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_0LG0RD_0RE1RB_1RF0RA_0LB---_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_10 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB1LE_---0LF_1RD0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB1RE_---0RF_1LD0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_11 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LE_1RF1LG_0LA1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RE_1LF1RG_0RA1RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_12 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1LA1LC_1RA1RB_1LG1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1RA1RC_1LA1LB_1RG1RD_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1LE0LF_0RB1RB_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1RE0RF_0LB1LB_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LE_0RB0LG_0RB1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RE_0LB0RG_0LB1RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_15 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LE0LD_1LE0LD_1RF0LA_1RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RE0RD_1RE0RD_1LF0RA_1LB0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2324_16 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE1LD_0LC0LD_1RF1RE_0RA0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1LE1RD_0RC0RD_1LF1LE_0LA0LD_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_17 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RE_1LF1LC_---1LC_1RA0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LE_1RF1RC_---1RC_1LA0LG_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_18 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LB1LD_1RG1RE_0LE0LF_1LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RB1RD_1LG1LE_0RE0RF_1RD1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_19 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD0RG_1RA1RE_1LC1LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD0LG_1LA1LE_1RC1RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_20 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_1RB1LF_0LG0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1RE0RD_1LB1RF_0RG0RE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_21 : ~halts (TM_from_str "1RB0RB_1RC1LB_1RD1LE_1LB1RF_---0LF_1RG0LC_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1LD1RE_1RB1LF_---0RF_1LG0RC_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_22 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_1LE1LB_0LF0LE_1LA1LF_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1LD---_1RE1RB_0RF0RE_1RA1RF_0LB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_23 : ~halts (TM_from_str "1RB0RC_0LA---_1LD0RG_1LE0LE_1LF0LD_1RA1LB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1RD0LG_1RE0RE_1RF0RD_1LA1RB_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2324_24 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RG_1LE0LA_1LF0LD_1RC0LF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1LD1LG_1RE0RA_1RF0RD_1LC0RF_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
