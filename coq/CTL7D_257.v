(* CTL7D_257.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 257) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_00 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1LE_1RA1RF_0LE1LA_0RG---_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD1RE_1LA1LF_0RE1RA_0LG---_0LD1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0RG_1LE0LB_0RF0LD_1RC1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD0LG_1RE0RB_0LF0RD_1LC1LE_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LF_1RE1LD_1LF0RA_---0LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RF_1LE1RD_1RF0LA_---0RG_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0RF_0RE1RC_1LB0LE_0LB1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0LF_0LE1LC_1RB0RE_0RB1LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_1RE1LG_1RB1RC_1LA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0RF_1LE1RG_1LB1LC_1RA1LB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_1RE1LG_1RB1RC_1LA1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0RF_1LE1RG_1LB1LC_1RA1LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_1RE1LG_1RB1RC_1LE1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0RF_1LE1RG_1LB1LC_1RE1LB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_1RA1LC_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RC_1LA1RC_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LG_1LA1RC_0RA1RF_0LC---_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RG_1RA1LC_0LA1LF_0RC---_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_0LB1LG_1RF0RA_1LE0RA_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD---_0RB1RG_1LF0LA_1RE0LA_0RD1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_0LB1LG_1RF0RA_1LF0RA_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD---_0RB1RG_1LF0LA_1RF0LA_0RD1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_0LE0LD_1RF0LC_0RA0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_0RE0RD_1LF0RC_0LA0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1LE1LG_0LB0RF_1RG1RB_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1RE1RG_0RB0LF_1LG1LB_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LE_1LE1LC_1LA0RG_1RB0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RE_1RE1RC_1RA0LG_1LB0RG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD1LD_1RE1RF_---0RB_1RA0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0LD1RD_1LE1LF_---0LB_1LA0RG_1RG0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_15 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LA_1RE0RC_1RF0RB_1RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RA_1LE0LC_1LF0LB_1LC1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_16 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LF_1LE1LD_1LB---_0RG1LA_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RF_1RE1RD_1RB---_0LG1RA_1RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_17 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LF_1LE1LG_1LB---_0RD1LA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RF_1RE1RG_1RB---_0LD1RA_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_18 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LF_1RE1RG_0RB0RD_1RB1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RF_1LE1LG_0LB0LD_1LB1RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_19 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_0RE0LC_---1LB_1LD1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_0LE0RC_---1RB_1RD1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_20 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_1RE0LC_---1LC_1LD1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_1LE0RC_---1RC_1RD1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_21 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RC_1LE1LG_1LB0LE_1RB0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1LC_1RE1RG_1RB0RE_1LB0LA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_22 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LA_0RE---_1RE1RA_0LG1LC_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RA_0LE---_1LE1LA_0RG1RC_1LG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_23 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LA_0RE0RE_1RA1RC_1RG---_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RA_0LE0LE_1LA1LC_1LG---_0LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_257_24 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LA_0RE0RE_1RA1RC_1RG---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RA_0LE0LE_1LA1LC_1LG---_0LC1RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
