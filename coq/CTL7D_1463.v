(* CTL7D_1463.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1463) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RF_0RG1RE_0RB1LB_1LA1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LF_0LG1LE_0LB1RB_1RA1RB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_01 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LD_0RE0RB_1RC1LF_0LG---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RD_0LE0LB_1LC1RF_0RG---_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_02 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LD1LA_1RE0LC_1RF---_0RG1RF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RD1RA_1LE0RC_1LF---_0LG1LF_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_03 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LA1LB_1RE1RB_---1RF_1RG0LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RA1RB_1LE1LB_---1LF_1LG0RD_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_04 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LF1LD_0LE0LG_1LA1RE_0RD0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RF1RD_0RE0RG_1RA1LE_0LD0LB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_05 : ~halts (TM_from_str "1RB1LC_0LC1LB_0RE0LD_1LA1RB_1RF1RE_1RD1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_0LE0RD_1RA1LB_1LF1LE_1LD1LG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RC_1LE0LA_1RF0LC_1RA0RG_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LC_1RE0RA_1LF0RC_1LA0LG_1LD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1463_07 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LG_1LE0LG_0LD0LF_0RA---_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_0LD0RG_1RE0RG_0RD0RF_0LA---_1RA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_08 : ~halts (TM_from_str "1RB1LC_0RC1LB_1LD0RG_1LE---_0LF1LF_0LG0LD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RB_1RD0LG_1RE---_0RF1RF_0RG0RD_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_09 : ~halts (TM_from_str "1RB1LC_1LA0LD_0LB0LG_1RD1RE_1LB1RF_0RE1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_0RB0RG_1LD1LE_1RB1LF_0LE1RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1463_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LD_1RA1RE_1RF0RG_1RB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RD_1LA1LE_1LF0LG_1LB0RF_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LF_1RB1RE_1RG0LC_1RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RF_1LB1LE_1LG0RC_1LG0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LE0LF_0RA1RB_0LG---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RE0RF_0LA1LB_0RG---_1RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LA_0LA0RE_1RA0LD_1RB1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0RA_0RA0LE_1LA0RD_1LB1LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_14 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_1RA1LD_0LF0LA_0RA---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_1LA1RD_0RF0RA_0LA---_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_15 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_---0RE_1RA0LF_0LA0RG_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_---0LE_1LA0RF_0RA0LG_1LF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_16 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0RF_---0RE_1RA0LF_0LA1LF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0LF_---0LE_1LA0RF_0RA1RF_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_17 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0RF_1RF0RB_1RG0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0LF_1LF0LB_1LG0LB_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_18 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LG_1RF0LE_---0RA_0LE0LB_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RG_1LF0RE_---0LA_0RE0RB_1RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_19 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LA_0LA0RE_0LA1RF_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RA_0RA0LE_0RA1LF_1LG0LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1463_20 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD1LG_1RE0RB_0RF1RG_1LD---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD1RG_1LE0LB_0LF1LG_1RD---_1RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_21 : ~halts (TM_from_str "1RB1LC_1LC---_1LD1LC_1RE0LD_0LA1RF_0RA1RG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1RD1RC_1LE0RD_0RA1LF_0LA1LG_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_22 : ~halts (TM_from_str "1RB1LC_1LC0RF_---1LD_0LE0LG_1LA0LE_1LA1RF_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_---1RD_0RE0RG_1RA0RE_1RA1LF_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_23 : ~halts (TM_from_str "1RB1LC_1LC0RF_---1RD_1LF0RE_1LE1RB_0LA1LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_---1LD_1RF0LE_1RE1LB_0RA1RG_1LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1463_24 : ~halts (TM_from_str "1RB1LC_1LC1LB_0LD1LA_1RE0LE_0RF0LG_0LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0RD1RA_1LE0RE_0LF0RG_0RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
