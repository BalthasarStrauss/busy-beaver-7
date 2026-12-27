(* CTL7D_4849.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4849) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LG1LD_1RE0LA_1RA0RF_1LA1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RG1RD_1LE0RA_1LA0LF_1RA1LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_01 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LB1LE_1LG0RC_0RE---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LE1RD_0RB1RE_1RG0LC_0LE---_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_02 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LD0LD_1LE1LD_1RF1LA_0RA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RD0RD_1RE1RD_1LF1RA_0LA1LF_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4849_03 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RG_0LA1LE_0RA1LF_1LC---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD0LG_0RA1RE_0LA1RF_1RC---_0LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_04 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD1LA_0RE---_0LF1RF_1RG1RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1LD1RA_0LE---_0RF1LF_1LG1LA_1RC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_05 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RB_1LE0LD_0RF0LG_---0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LB_1RE0RD_0LF0RG_---0RG_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_06 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_1RF0RG_1RB0RF_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE---_1LF0LG_1LB0LF_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_07 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0LE_0RG1RE_1RF1LA_0LA---_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0RE_0LG1LE_1LF1RA_0RA---_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_08 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD1RF_1RA0LE_1LD0LD_0RG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD1LF_1LA0RE_1RD0RD_0LG---_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_09 : ~halts (TM_from_str "1RB0LC_1RC1RB_1RD0RC_1LE1LB_1LF0LE_1LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1LD0LC_1RE1RB_1RF0RE_1RB0RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LD_1RE1LC_0RF1LA_1RG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RD_1LE1RC_0LF1RA_1LG1LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_11 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1LD_1RE1LC_0RF1RA_---1RE_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_0RD1RD_1LE1RC_0LF1LA_---1LE_1LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_12 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LC1LA_1RE1RG_0RF0RE_1LB0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LD_1RC1RA_1LE1LG_0LF0LE_1RB0RB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_13 : ~halts (TM_from_str "1RB0LD_0LC1RB_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LB_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_14 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LD1RC_1LG1LA_0RC0LF_---1RB_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RD1LC_1RG1RA_0LC0RF_---1LB_0LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_15 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD1LC_0RF1LB_1RG0RD_1LF1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1LD1RC_0LF1RB_1LG0LD_1RF1RA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_16 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RF1RD_0LE1LD_1LC1LE_0RA1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_0LF1LD_0RE1RD_1RC1RE_0LA1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_17 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LD1LC_0RE1LF_0RB1RE_0LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1RD1RC_0LE1RF_0LB1LE_0RC1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_18 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1LC_1RE1LD_0RB1LF_0RB0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LD1RC_1LE1RD_0LB1RF_0LB0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_19 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1LC_1RE1LD_0RB1LF_1RD0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LD1RC_1LE1RD_0LB1RF_1LD0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_20 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0LF_0RE1LD_1RF1RA_1LG1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD0RF_0LE1RD_1LF1LA_1RG1RG_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_21 : ~halts (TM_from_str "1RB0LD_0RC0LG_1RD1RF_1LE1LE_0LA0LE_1RG---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1LD1LF_1RE1RE_0RA0RE_1LG---_0LA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_22 : ~halts (TM_from_str "1RB0LD_0RC0RA_1RD0RC_1LE0LC_1RC0LF_1LA0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1LD0LC_1RE0RC_1LC0RF_1RA0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_23 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0LA_1LA0LF_1RB1LE_1LG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0RA_1RA0RF_1LB1RE_1RG1LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4849_24 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD1LA_1LA1LD_0RF0LA_---1RG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD1RA_1RA1RD_0LF0RA_---1LG_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
