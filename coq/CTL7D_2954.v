(* CTL7D_2954.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2954) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RB0LE_1LC1RB_0LE0LB_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LB0RE_1RC1LB_0RE0RB_1LD1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LF1LE_1LB0LA_0RB0LD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RF1RE_1RB0RA_0LB0RD_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LF1LE_1LB0LA_0RB1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RF1RE_1RB0RA_0LB1RG_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2954_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_1LE0LE_0RF0LD_1LA1RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LE_1RE0RE_0LF0RD_1RA1LA_1LB1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_04 : ~halts (TM_from_str "1RB---_1RC1LB_0LC1LD_1LA1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0RC1RD_1RA1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_05 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_0RG0LE_1LC0LF_1LG1LA_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LG_0LG0RE_1RC0RF_1RG1RA_0LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2954_06 : ~halts (TM_from_str "1RB---_1RC1LD_1LD1RA_1RE1LE_1RF0RB_0LE0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RD1LA_1LE1RE_1LF0LB_0RE0RG_0RF1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_07 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RE_1LB1LD_0RF1RC_0LD1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LE_1RB1RD_0LF1LC_0RD1LG_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_08 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0RE_0LE1LD_0RF1LB_0LA0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0RD0LE_0RE1RD_0LF1RB_0RA0RD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_09 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RC_0RE1LE_1RG0LF_0RC0LE_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD0LC_0LE1RE_1LG0RF_0LC0RE_1RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_10 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1RF0LE_1RB0LD_1LB0LB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_1LF0RE_1LB0RD_1RB0RB_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_11 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RC1LE_0LF0LD_0RA0LF_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LG_1LC1RE_0RF0RD_0LA0RF_1LF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_12 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LF1LD_0LE0LA_1RA1LG_0RE1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LB_1RF1RD_0RE0RA_1LA1RG_0LE1LF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2954_13 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RE0LD_1LA1LG_1RF0LB_1LA0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LE0RD_1RA1RG_1LF0RB_1RA0LC_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_14 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LG0LD_1RE1LB_1RF0RC_1LD0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RG0RD_1LE1RB_1LF0LC_1RD0LF_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_15 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_16 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_1LF1LE_0RG1LD_0LG0LF_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_1RF1RE_0LG1RD_0RG0RF_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_17 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB0RE_0RA0LB_1RF0RA_0LA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB0LE_0LA0RB_1LF0LA_0RA0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2954_18 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0RB_---1LA_1RF1RG_1LG0RD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD0LB_---1RA_1LF1LG_1RG0LD_1LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_19 : ~halts (TM_from_str "1RB0LB_0RC0LF_0RD1RE_1LB0LA_1RF1LD_1RG1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_0LD1LE_1RB0RA_1LF1RD_1LG1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_20 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RC_1RB0LG_0RF0RA_1LG---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD1LC_1LB0RG_0LF0LA_1RG---_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_21 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD0RB_1LE0LG_0RD0LF_1RE---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LC_1RD0LB_1RE0RG_0LD0RF_1LE---_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_22 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF0RG_1RC1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF0LG_1LC1LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_23 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LD1LC_1RE0LB_---1RF_0RG0LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1RD1RC_1LE0RB_---1LF_0LG0RE_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2954_24 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RD1LC_1LE0RC_---0LF_1LB1LA_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1LD1RC_1RE0LC_---0RF_1RB1RA_0RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
