(* CTL7D_981.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 981) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_00 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LA_---0LE_1RA1LA_0RG1RA_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RA_---0RE_1LA1RA_0LG1LA_1LD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_01 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LA_0RE0LD_1RA---_1RG1RF_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RA_0LE0RD_1LA---_1LG1LF_0RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_981_02 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LA_1LA1LE_1LB1RB_0RG0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RA_1RA1RE_1RB1LB_0LG0LE_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_03 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LA_1LE0LD_1RB0LC_1RG---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RA_1RE0RD_1LB0RC_1LG---_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_04 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LE_1RA0RC_1LB0RE_---1LG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RE_1LA0LC_1RB0LE_---1RG_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_05 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD1RC_1RE0LE_0RA0LD_0RG---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD1LC_1LE0RE_0LA0RD_0LG---_0LC0LG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_06 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD1LD_1LE0LF_1RD---_1LF1LB_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD1RD_1RE0RF_1LD---_1RF1RB_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_07 : ~halts (TM_from_str "1RB1LC_1LA1RG_0RD0LC_1LB1RE_---0LF_1RC0RB_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_0LD0RC_1RB1LE_---0RF_1LC0LB_1LF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_08 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LA_1RE0LB_1RB0RF_---1RG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD0RA_1LE0RB_1LB0LF_---1LG_0LD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_09 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LA_1RE0RF_---1RD_0RE1RB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD0RA_1LE0LF_---1LD_0LE1LB_1LF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_10 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LA_0RE0LA_1RB0LF_1RD1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD1RA_0LE0RA_1LB0RF_1LD1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_11 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LC_1LE1RD_1RF0LE_1RB---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1LD0RC_1RE1LD_1LF0RE_1LB---_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_12 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LF_1RE0LD_1LF1RE_1RE1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1LD0RF_1LE0RD_1RF1LE_1LE1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_13 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD1LG_---1RE_0LC0RF_1LC0RA_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1LD1RG_---1LE_0RC0LF_1RC0LA_0RA0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_14 : ~halts (TM_from_str "1RB1LC_1LB0RC_1RG1LD_0LE0LF_1RD1LE_---1LA_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0LC_1LG1RD_0RE0RF_1LD1RE_---1RA_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_15 : ~halts (TM_from_str "1RB1LC_1LB1LC_1LD0RF_0LE0LG_1RA0LC_1RC1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1RC_1RD0LF_0RE0RG_1LA0RC_1LC1LE_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_16 : ~halts (TM_from_str "1RB1LC_1LB1RA_1RC0LD_1LA1LE_1RG1LF_0RB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LA_1LC0RD_1RA1RE_1LG1RF_0LB1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_17 : ~halts (TM_from_str "1RB1LC_1LB1RA_1RE0LD_0LC0LA_0RC1RF_1RG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LA_1LE0RD_0RC0RA_0LC1LF_1LG---_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_18 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LD0LA_1RD0RE_1LF1RE_0LD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LC_0RD0RA_1LD0LE_1RF1LE_0RD0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_19 : ~halts (TM_from_str "1RB1LC_1LB1RC_0RF1LD_0LE0RC_1RC1LE_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LC_0LF1RD_0RE0LC_1LC1RE_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_20 : ~halts (TM_from_str "1RB1LC_1LC---_0LA0LD_0RE0LA_1LD1RF_1RE0RG_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0RA0RD_0LE0RA_1RD1LF_1LE0LG_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_21 : ~halts (TM_from_str "1RB1LC_1LC---_0LG1LD_1RE1RF_0RA0RF_1RG0LA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0RG1RD_1LE1LF_0LA0LF_1LG0RA_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_22 : ~halts (TM_from_str "1RB1LC_1LC---_0RE1LD_0LC0LG_1RE1RF_0RA1LD_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0LE1RD_0RC0RG_1LE1LF_0LA1RD_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_23 : ~halts (TM_from_str "1RB1LC_1LC---_0RG0LD_1LE0LA_0LF0RF_1LC1RB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0LG0RD_1RE0RA_0RF0LF_1RC1LB_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_981_24 : ~halts (TM_from_str "1RB1LC_1LC---_0RG0LD_1LE0LA_0LF0RF_1LG0LG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0LG0RD_1RE0RA_0RF0LF_1RG0RG_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
