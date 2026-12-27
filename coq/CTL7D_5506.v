(* CTL7D_5506.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5506) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_00 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF0LD_0LE0LC_0RF1RB_0RC0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1LF0RD_0RE0RC_0LF1LB_0LC0RB_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_01 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0RA_1LB0LD_0RG0LF_0LD0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD0LA_1RB0RD_0LG0RF_0RD0RG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_02 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LB0RD_1LE0RF_0LD0LF_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RB0LD_1RE0LF_0RD0RF_1RG---_0RA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_03 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1RG_1LA0LE_0RB0LD_0LA---_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD1LG_1RA0RE_0LB0RD_0RA---_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_04 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD1RF_1LB0LE_0RF0LD_1RC1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RG_1RD1LF_1RB0RE_0LF0RD_1LC1RA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5506_05 : ~halts (TM_from_str "1RB0RA_1RC1RE_0RD1RA_1LE1RC_0LF---_1LG0LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_0LD1LA_1RE1LC_0RF---_1RG0RG_0LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_06 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD---_1LA0LE_0RF0LD_0RG1LA_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD---_1RA0RE_0LF0RD_0LG1RA_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_07 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RG_1LA0LE_0RB0LD_1RC---_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LG_1RA0RE_0LB0RD_1LC---_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_08 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1LB0LF_0LA1LG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LC_0RA1RE_1RB0RF_0RA1RG_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_09 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_0RE1LB_0LG1LF_0LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RD1LC_0LE1RB_0RG1RF_0RA0RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_10 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_0LF0LG_0RB---_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LC_0RA1RE_0RF0RG_0LB---_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_11 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LE0LG_---0LF_1RB1LB_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1RE0RG_---0RF_1LB1RB_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_12 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RB0LB_1LG1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1LB0RB_1RG1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_13 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RE1LD_1LB1LF_0RA1RA_0LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0LE1RD_1RB1RF_0LA1LA_0RG0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_14 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LD1RA_0LC1LE_0LF1LG_1RA---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_1RD1LA_0RC1RE_0RF1RG_1LA---_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_15 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_0LG0LF_0RF0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RD1LC_1RA1RE_0RG0RF_0LF0RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_16 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LC1RA_1LD0RE_1RG0RF_1LA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RC1LA_1RD0LE_1LG0LF_1RA0LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_17 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LC1RA_1LF1RE_0RB0RE_1LG1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RC1LA_1RF1LE_0LB0LE_1RG1RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_18 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LA1LD_0RA0LE_0LA1RF_1RE0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RA1RD_0LA0RE_0RA1LF_1LE0LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_19 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1RD_1LE1RF_1RC0LE_1LG1RA_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0LF1LD_1RE1LF_1LC0RE_1RG1LA_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5506_20 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RG1LD_1RE0LF_1LD1RD_1RA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RA_1LG1RD_1LE0RF_1RD1LD_1LA0RD_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_21 : ~halts (TM_from_str "1RB0RC_0LC0LE_1RA1LD_0RA0LE_1LF0LD_1LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RE_1LA1RD_0LA0RE_1RF0RD_1RC1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_22 : ~halts (TM_from_str "1RB0RC_0LC1RA_0RA1LD_0LE0LF_1LB0LG_1LD1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_0LA1RD_0RE0RF_1RB0RG_1RD1RC_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_23 : ~halts (TM_from_str "1RB0RC_0LC1RA_0RA1LD_0LE0LF_1LB1LG_1LD1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_0LA1RD_0RE0RF_1RB1RG_1RD1RC_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5506_24 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LB_1LE0RD_1LF1LC_1LG0LA_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RB_1RE0LD_1RF1RC_1RG0RA_0LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
