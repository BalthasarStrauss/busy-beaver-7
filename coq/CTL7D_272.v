(* CTL7D_272.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 272) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_00 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD1RG_1LE0LB_0LF---_1LB0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD1LG_1RE0RB_0RF---_1RB0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_01 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD1LE_1LE0RF_0LB1LA_0RG1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1LD1RE_1RE0LF_0RB1RA_0LG1LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_02 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD1LE_1LE0RF_0LB1LA_1RG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1LD1RE_1RE0LF_0RB1RA_1LG1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_03 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD1LE_1LE0RF_0LB1LA_1RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1LD1RE_1RE0LF_0RB1RA_1LG1LA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_04 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LA1RD_0RB0RA_0LF0RC_---0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RA1LD_0LB0LA_0RF0LC_---0RG_1LD0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_05 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1LF_0LA0LB_0LC1RC_0RA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1RF_0RA0RB_0RC1LC_0LA1LG_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_06 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1LF_0LA0LB_0LC1RG_0RA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1RF_0RA0RB_0RC1LG_0LA1LG_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_07 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1LF_0LA0LB_1LF1RG_0RA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1RF_0RA0RB_1RF1LG_0LA1LG_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_08 : ~halts (TM_from_str "1RB0LC_1RC1LF_0LD0LF_1RG1LE_0LA0LF_0LB0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_0RD0RF_1LG1RE_0RA0RF_0RB0LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_09 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0LD_0LE1RB_1LA1LD_0LG0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD0RD_0RE1LB_1RA1RD_0RG0RB_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_10 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD0LD_1LA0RE_1LG1LC_0RA1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1RD0RD_1RA0LE_1RG1RC_0LA1LF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_11 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD0LG_1RE1LD_1LB0RD_1LF0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1RD0RG_1LE1RD_1RB0LD_1RF0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_272_12 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LA1RD_0LE0RG_0LF0LE_1RF0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1RA1LD_0RE0LG_0RF0RE_1LF0LA_---1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_272_13 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD1RF_0RA0LE_1RB0LB_0RG---_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1RD1LF_0LA0RE_1LB0RB_0LG---_0RD1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_14 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1LA_0LE0LD_0LF0RG_1RF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD1RA_0RE0RD_0RF0LG_1LF1LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_15 : ~halts (TM_from_str "1RB0LC_1RC1RA_1RD1LF_1LE0RG_1RA1LC_1LC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1LD1RF_1RE0LG_1LA1RC_1RC1RE_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_16 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD1RF_1RA0LE_1LD0LD_0RG---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD1LF_1LA0RE_1RD0RD_0LG---_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_17 : ~halts (TM_from_str "1RB0LC_1RC1RB_1RD0RF_1RE0LG_1LA0LD_1LE1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1LD0LF_1LE0RG_1RA0RD_1RE1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_18 : ~halts (TM_from_str "1RB0LC_1RC1RC_1LD0RB_1LF1LE_0LF0LD_1RG1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LC_1RD0LB_1RF1RE_0RF0RD_1LG1RA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_272_19 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LC_0RB0RE_0RF1RG_---1RG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RC_0LB0LE_0LF1LG_---1LG_1RA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_20 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LC_0RG1RE_1RF0LE_0RE1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RC_0LG1LE_1LF0RE_0LE1LA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_21 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LC_1RG1RE_1RF0LE_0RE1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RC_1LG1LE_1LF0RE_0LE1LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_22 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LD_1RC1RE_1LC0RF_0RG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RD_1LC1LE_1RC0LF_0LG1LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_23 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1LE_0LG1LC_1RF0RA_---0RE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1RE_0RG1RC_1LF0LA_---0LE_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_272_24 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD1LC_1LE1LD_0RF1LG_0RA1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0RD1RC_1RE1RD_0LF1RG_0LA1LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
