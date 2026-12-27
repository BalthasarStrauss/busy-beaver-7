(* CTL7D_3013.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3013) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_00 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RB1RD_0RA0LE_1LF0LE_1LG1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1LB1LD_0LA0RE_1RF0RE_1RG1RA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_01 : ~halts (TM_from_str "1RB1LB_1LC0LC_1LD1LB_0RD1RE_0RA1RF_1RG1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RC_1RD1RB_0LD1LE_0LA1LF_1LG1LD_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_02 : ~halts (TM_from_str "1RB1LB_1LC0RC_1LD0LC_1RE0LB_1RF0RD_1RA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1RD0RC_1LE0RB_1LF0LD_1LA1LG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_03 : ~halts (TM_from_str "1RB1LB_1LC0RD_---1LD_1LE0LG_1RF0RF_1LA1RE_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_---1RD_1RE0RG_1LF0LF_1RA1LE_0RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_04 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RE1LD_1RA0LA_---1RF_1LG1RA_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LE1RD_1LA0RA_---1LF_1RG1LA_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_05 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1LE0RF_1RG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1RE0LF_1LG0RD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_06 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1RG0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1LG0RC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_07 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RE_1RB1LE_0RG1LC_1LE0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LE_1LB1RE_0LG1RC_1RE0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3013_08 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD0RC_1LE0LA_1RF0LA_0RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1RD0LC_1RE0RA_1LF0RA_0LF1LG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_09 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LC_1LE0RA_1RF1LE_0RB1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RC_1RE0LA_1LF1RE_0LB1LG_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_10 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LE_0RC1LB_1RF0LF_1RF1RG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD1RE_0LC1RB_1LF0RF_1LF1LG_1RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_11 : ~halts (TM_from_str "1RB1LC_0LA0LG_0LD1LB_1RE1LD_0RF1RE_1LA1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RG_0RD1RB_1LE1RD_0LF1LE_1RA1LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_12 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD1LC_1RE0LE_0RF0LG_1LA0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD1RC_1LE0RE_0LF0RG_1RA0LC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_13 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_0RE1RD_0LA1RF_0RG1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_0LE1LD_0RA1LF_0LG1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_14 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_1LD0RE_---1RF_0RG1RD_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_1RD0LE_---1LF_0LG1LD_1RB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_15 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0LF1RE_0RB1RE_0RG1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0RF1LE_0LB1LE_0LG1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_16 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1LE_0RB1RE_1LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1RE_0LB1LE_1RG1LF_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_17 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1LB_---1LG_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1RB_---1RG_0LG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_18 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_1RG0LE_1LA0RF_1RE0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_1LG0RE_1RA0LF_1LE0LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_19 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RF_0RG1RE_0RB1LB_0RE1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LF_0LG1LE_0LB1RB_0LE1RF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_20 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RF_1RG1RE_0RB1LB_1RC1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LF_1LG1LE_0LB1RB_1LC1RB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_21 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LA_1RE0LC_1RF0RD_1LA1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LG_1RD0RA_1LE0RC_1LF0LD_1RA1LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_22 : ~halts (TM_from_str "1RB1LC_0LC1RF_1LE1RD_0LE0RG_1LA1LD_0RA---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1RE1LD_0RE0LG_1RA1RD_0LA---_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_23 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD0RE_1RE0RC_1LA1LE_1RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1LD0LE_1LE0LC_1RA1RE_1LG0RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3013_24 : ~halts (TM_from_str "1RB1LC_0RC1LB_1RD1LG_1RE0RE_1LF0RE_0LB1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RB_1LD1RG_1LE0LE_1RF0LE_0RB1RA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
