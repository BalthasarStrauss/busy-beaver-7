(* CTL7D_3286.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3286) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_00 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RD1LD_1RE0LG_1RF0RC_0RG---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RA_0LD1RD_1LE0RG_1LF0LC_0LG---_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_01 : ~halts (TM_from_str "1RB1RG_0LC0RF_0LD1LB_1LE0LA_1RB0LE_1RA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_0RD1RB_1RE0RA_1LB0RE_1LA0LE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_02 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA1LC_0RG0RE_1RF0RC_1RG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RA1RC_0LG0LE_1LF0LC_1LG---_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3286_03 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD0LA_1LB0RG_1LB1RF_---0LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RE_1LD0RA_1RB0LG_1RB1LF_---0RB_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_04 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD1RB_1RE0RD_1RF0RC_0LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD1LB_1LE0LD_1LF0LC_0RA0RF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_05 : ~halts (TM_from_str "1RB1RG_0RC1RE_0LC1LD_1LE0LC_1LA0LF_1RC0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_0RC1RD_1RE0RC_1RA0RF_1LC0LA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3286_06 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RA_0LE0LD_1RB0LB_1LD1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LA_0RE0RD_1LB0RB_1RD1LB_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_07 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD0RD_1RE1LG_1LB---_0RA0LD_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1LD0LD_1LE1RG_1RB---_0LA0RD_0RF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_08 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1RC_1LE0RA_1RF0LF_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1LC_1RE0LA_1LF0RF_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_09 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LD0LB_1RE1LC_1RF1RG_0RA1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0RD0RB_1LE1RC_1LF1LG_0LA1LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_---0LD_1RE0LE_1RF1LC_1LG0LB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_---0RD_1LE0RE_1LF1RC_1RG0RB_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RE0LA_1RA1LF_0LC1LE_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LE0RA_1LA1RF_0RC1RE_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF0LD_1RA0LC_1RF1RD_1RA0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF0RD_1LA0RC_1LF1LD_1LA0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LD_1LE0LB_0LF0LC_0RA1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RD_1RE0RB_0RF0RC_0LA1LB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_14 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RD0LB_1LG1RE_0RF1RA_---0LC_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0LD0RB_1RG1LE_0LF1LA_---0RC_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_15 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LC_0RE0LC_1RA1RF_0RE1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RC_0LE0RC_1LA1LF_0LE1LE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_16 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RF0LD_1LA0RA_1RF0LB_---1RD_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LF0RD_1RA0LA_1LF0RB_---1LD_1LF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_17 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA1RD_---1RE_1LB0RB_1RE0LB_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0LA1LD_---1LE_1RB0LB_1LE0RB_0LC1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_18 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_0LE0LD_0LF1RA_1RF0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_0RE0RD_0RF1LA_1LF0LB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_19 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LE1LD_0LE1LC_1RF0LC_1LG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RE1RD_0RE1RC_1LF0RC_1RG1LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LF1LD_0RE0RC_1RF0LB_0RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RF1RD_0LE0LC_1LF0RB_0LA0RC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_21 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0RA_0LE0RE_0LF1LE_1RB0LD_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0LA_0RE0LE_0RF1RE_1LB0RD_0LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_22 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1RE_---1LB_1RF1RE_1LG0RD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1LE_---1RB_1LF1LE_1RG0LD_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_23 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1RC_1LE0RA_1RF0LF_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD1LC_1RE0LA_1LF0RF_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3286_24 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LC_1RE1RF_1LC1LE_---0RA_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD0RC_1LE1LF_1RC1RE_---0LA_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
