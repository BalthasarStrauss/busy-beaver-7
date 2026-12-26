(* CTL7D_2295.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2295) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LC0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RC0LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_01 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1LA_1RF0RE_0LC1RA_1RA---_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0RD1RA_1LF0LE_0RC1LA_1LA---_1LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LA0LD_1LE1LC_0RB0LB_1LA---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RA0RD_1RE1RC_0LB0RB_1RA---_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_04 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RC_1RE0LD_1LF1RA_1LD1LF_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LC_1LE0RD_1RF1LA_1RD1RF_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA---_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA---_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_06 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0LA_1RA0LE_1RA0LF_1RE1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0RA_1LA0RE_1LA0RF_1LE1RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_07 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0LC_1RE0LC_0RA1RF_1RE---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0RC_1LE0RC_0LA1LF_1LE---_0RC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2295_08 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0LA_1LA1LD_0RF1RE_1RC---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_0RD0RA_1RA1RD_0LF1LE_1LC---_1LA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_09 : ~halts (TM_from_str "1RB0RG_1RC0RE_0RD1RA_0LE---_1LF1LF_1LG0LF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_0LD1LA_0RE---_1RF1RF_1RG0RF_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_10 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_1LB0LE_0LF0LB_0RD0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LA_1RB0RE_0RF0RB_0LD0RC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_11 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RC_1LA1LE_1LF0LD_0LA1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LC_1RA1RE_1RF0RD_0RA1LE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_12 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD1RC_1LE0RA_1RB0LF_1LC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD1LC_1RE0LA_1LB0RF_1RC0RE_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_13 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_0RE1RG_---1RF_0LG1RD_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD1RB_0LE1LG_---1LF_0RG1LD_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_14 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LA0LD_1RE0LE_0RF1LG_1LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RA0RD_1LE0RE_0LF1RG_1RC1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_15 : ~halts (TM_from_str "1RB1LA_0LC0RA_---1LD_1LE1LF_0RE1LF_1RG0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_---1RD_1RE1RF_0LE1RF_1LG0RG_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_16 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LC0RB_0LE1RF_1RA1LE_0RG0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1RC0LB_0RE1LF_1LA1RE_0LG0LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_17 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RB_1LD1LE_0LA0LF_1LG1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0LB_1RD1RE_0RA0RF_1RG1RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_18 : ~halts (TM_from_str "1RB1LA_0RC0LF_1LB0RD_1LE1RF_1LE0LA_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1RB0LD_1RE1LF_1RE0RA_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_19 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1LE1RG_1RA1LE_1LB1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1RE1LG_1LA1RE_1RB1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_20 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0LF_1LE0LC_0RA1LC_0RE1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0RF_1RE0RC_0LA1RC_0LE1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_21 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RC_1LA0LG_1LF1RE_0LB1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD1LC_1RA0RG_1RF1LE_0RB1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_22 : ~halts (TM_from_str "1RB1LA_0RC1LB_1RD1LD_1RE0RG_1LF1RC_1LA0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RB_1LD1RD_1LE0LG_1RF1LC_1RA0RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_23 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RB_0LE1LB_1LG0LF_1LD1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LB_0RE1RB_1RG0RF_1RD1LD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2295_24 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE0LG_1LB1LF_0LA0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE0RG_1RB1RF_0RA0RD_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
