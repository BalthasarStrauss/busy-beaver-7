(* CTL7D_950.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 950) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1LG_1RE1LF_1RG1RB_0LA---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD1RG_1LE1RF_1LG1LB_0RA---_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_950_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RA0LD_1RA1RE_1RF0RG_1RB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LA0RD_1LA1LE_1LF0LG_1LB0RF_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_950_02 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB1LF_---1RE_1RB0RC_1RD0LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB1RF_---1LE_1LB0LC_1LD0RG_1LB0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RC0LB_1LB1RE_---0RF_1RG1RF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LC0RB_1RB1LE_---0LF_1LG1LF_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD0LA_0LF0RE_1RG0LC_1RA1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LD0RA_0RF0LE_1LG0RC_1LA1LA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_950_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD---_1LB0LF_0RG1RB_1LG1LD_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD---_1RB0RF_0LG1LB_1RG1RD_1LD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0LG_1RF1LA_0RD1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0RG_1LF1RA_0LD1LB_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0LG_1RF1LE_---0RD_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0RG_1LF1RE_---0LD_0LC1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0LG_1RF1LE_---0RD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0RG_1LF1RE_---0LD_0LC1LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0LG_1RF1LE_---0RD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0RG_1LF1RE_---0LD_1LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0RC_1RF1LE_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0LC_1LF1RE_---0LG_1LA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA1LC_1RF1LE_---0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA1RC_1LF1RE_---0LG_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA1LG_1RF1LA_0RD0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA1RG_1LF1RA_0LD0RF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA1RD_1RF1LE_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA1LD_1LF1RE_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA1RD_1RF1LE_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA1LD_1LF1RE_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_15 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA1RG_1RF1LE_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA1LG_1LF1RE_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_16 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RC1RA_1RF1LE_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LC1LA_1LF1RE_---0LG_1LA0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_17 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1LF_0RB0LD_1LA1RE_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1RF_0LB0RD_1RA1LE_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_18 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1LF_1LA0LD_1LA1RE_0LG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1RF_1RA0RD_1RA1LE_0RG0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_19 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1LF_1LA0LD_1LA1RE_0LG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1RF_1RA0RD_1RA1LE_0RG0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_20 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LA_0RF0LB_1RF1RG_1LA1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RA_0LF0RB_1LF1LG_1RA1LD_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_21 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LB_---1LB_1LG0RF_0RA1RE_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RB_---1RB_1RG0LF_0LA1LE_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_22 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LD_1LG1LB_0RA1RF_0RD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RD_1RG1RB_0LA1LF_0LD1LB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_23 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LF_---1LB_1LG0RF_1LA1RE_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RF_---1RB_1RG0LF_1RA1LE_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_950_24 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD1LG_---1LB_1RA1RF_1RE0LC_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD1RG_---1RB_1LA1LF_1LE0RC_0RE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
