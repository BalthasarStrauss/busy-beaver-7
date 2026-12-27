(* CTL7D_2897.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2897) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LC_1RE0LB_0RG0RA_0RC1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RC_1LE0RB_0LG0LA_0LC1LC_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_01 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RE1LD_1LC0LB_---1RF_0RA0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LE1RD_1RC0RB_---1LF_0LA0RG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_02 : ~halts (TM_from_str "1RB0RD_1LC1LD_0RA1LD_1LE0LF_1LF0LG_1RC0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RD_0LA1RD_1RE0RF_1RF0RG_1LC0LD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_03 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RA1RF_1LB1LB_0RG1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LA1LF_1RB1RB_0LG1LA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_04 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE---_0RF0LE_0RC1RG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LA0RB_1LE---_0LF0RE_0LC1LG_0LC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_05 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD1LB_0LB0RE_1RA1RF_---0LD_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD1RB_0RB0LE_1LA1LF_---0RD_0RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_06 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LE1LA_0RE1RF_1LA1LF_0RG1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0RE1RA_0LE1LF_1RA1RF_0LG1RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_07 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LD0LC_1RA1LE_0LB1LF_---1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RD0RC_1LA1RE_0RB1RF_---1RG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_08 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LB_1RA0LC_0RF0RG_1LG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RB_1LA0RC_0LF0LG_1RG1LC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_09 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1LD0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1RD0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2897_10 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE1LD_0LB0LD_0LF---_1RA0RF_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RE1RD_0RB0RD_0RF---_1LA0LF_1LA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_11 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA1RG_1RA0LE_1LD0LF_1LE1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_1RA1LG_1LA0RE_1RD0RF_1RE1RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_12 : ~halts (TM_from_str "1RB0RD_1RC1LA_1LA0RD_1RA0LE_1LD0LF_1LG1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RA_1RA0LD_1LA0RE_1RD0RF_1RG1RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0LE_---1LE_0LC0RA_1RG0RF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0RE_---1RE_0RC0LA_1LG0LF_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_14 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LA0RA_1LE0LA_1LF1RF_1LC0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RA0LA_1RE0RA_1RF1LF_1RC0RE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_15 : ~halts (TM_from_str "1RB0RE_0LC0LG_1RE0LD_1LC1LF_1RA0RE_0LB---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_1LE0RD_1RC1RF_1LA0LE_0RB---_0LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_16 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LE0RD_1LB1LC_1RA0LF_0LC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1RE0LD_1RB1RC_1LA0RF_0RC1RG_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_17 : ~halts (TM_from_str "1RB0RE_0LC0RD_1LD1LC_0LE0LB_0RF1RG_1RA---_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LD_1RD1RC_0RE0RB_0LF1LG_1LA---_1RC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2897_18 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0LA_0RD0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0RA_0LD0LG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_19 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LA1LD_1RA1LE_1LC1LF_0LB---_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RA1RD_1LA1RE_1RC1RF_0RB---_0LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_20 : ~halts (TM_from_str "1RB0RE_0LC1LD_---0RD_1LA0LE_1RF0LF_0RG0LC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RD_---0LD_1RA0RE_1LF0RF_0LG0RC_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_21 : ~halts (TM_from_str "1RB0RE_0RC1LC_0RD0LA_1LD0RE_1LF1LA_0LG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_0LD0RA_1RD0LE_1RF1RA_0RG---_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_22 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LC0RD_1RA0LE_0RF1LF_0LG0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1RC0LD_1LA0RE_0LF1RF_0RG0RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_23 : ~halts (TM_from_str "1RB0RE_0RC1RB_1RD1RE_1LE0LF_1RA0LD_1LG1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_1LD1LE_1RE0RF_1LA0RD_1RG1RD_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2897_24 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LG_1RF0LD_0RD0RC_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA0RD_1RC0RG_1LF0RD_0LD0LC_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
