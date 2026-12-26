(* CTL7D_1314.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1314) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_00 : ~halts (TM_from_str "1RB1RA_1LB1LC_0RD1LF_---1RE_0RF1LA_1LC0LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_0LD1RF_---1LE_0LF1RA_1RC0RG_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_01 : ~halts (TM_from_str "1RB1RA_1LB1LC_0RD1LF_---1RE_0RF1RA_1LC0LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_0LD1RF_---1LE_0LF1LA_1RC0RG_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_02 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LD_1LE0LG_0LF0LE_1RF0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1RD_1RE0RG_0RF0RE_1LF0LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_03 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LE_1RA0LC_1LC1RF_0RG0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1RE_1LA0RC_1RC1LF_0LG0LE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_04 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LF_1RE1LD_1LA0RD_---0LG_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1RF_1LE1RD_1RA0LD_---0RG_0RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_05 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RC0RD_1RG0LE_1LF1LE_0RB1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LC0LD_1LG0RE_1RF1RE_0LB1RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_06 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RC0RD_1RG0LE_1LF1LE_1RC1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LC0LD_1LG0RE_1RF1RE_1LC1RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_07 : ~halts (TM_from_str "1RB1RA_1LC---_1LD0LC_0RE0LE_1RF1RD_0RG1RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_1RD0RC_0LE0RE_1LF1LD_0LG1LD_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1314_08 : ~halts (TM_from_str "1RB1RA_1LC0LA_1LF0RD_1RC0RE_0LD1RC_1LA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RA_1RF0LD_1LC0LE_0RD1LC_1RA1RG_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_09 : ~halts (TM_from_str "1RB1RA_1LC0LB_0RA1LD_1LB1LE_0RC0RF_0LC1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_0LA1RD_1RB1RE_0LC0LF_0RC1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_10 : ~halts (TM_from_str "1RB1RA_1LC0LB_0RA1LD_1LB1LE_0RC0RF_1RB1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_0LA1RD_1RB1RE_0LC0LF_1LB1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_11 : ~halts (TM_from_str "1RB1RA_1LC0LB_1RE0LD_0LB0LG_1RF1RE_0RB1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1LE0RD_0RB0RG_1LF1LE_0LB1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_12 : ~halts (TM_from_str "1RB1RA_1LC0LB_1RF0LD_1LE0LG_0RB1LA_1RE1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1LF0RD_1RE0RG_0LB1RA_1LE1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_13 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RA1LD_0LB1LE_1RF1LB_1RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LA1RD_0RB1RE_1LF1RB_1LG1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_14 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD0LB_1RF1RE_0RC---_0RG1RD_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD0RB_1LF1LE_0LC---_0LG1LD_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_15 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0LF1RE_---0RF_1LF1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0RF1LE_---0LF_1RF1LG_0LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_16 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_0RC1RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_0LC1LG_0LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_17 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_0RC1RG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_0LC1LG_1LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_18 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_0RC1RG_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_0LC1LG_1LF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_19 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LC1RG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RC1LG_0RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_20 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LC1RG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RC1LG_0RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_21 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LC1RG_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RC1LG_0RG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_22 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LC1RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RC1LG_0LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_23 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LF0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RF0LG_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1314_24 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LF1RG_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RF1LG_0RG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
