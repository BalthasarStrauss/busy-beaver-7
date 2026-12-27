(* CTL7D_5661.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5661) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_00 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LF0LD_1LE0RD_1RF1LB_---0RG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RF0RD_1RE0LD_1LF1RB_---0LG_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF1LD_1LA0LC_1RB0LD_1LB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0LF1RD_1RA0RC_1LB0RD_1RB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_1LE---_0LC0RB_1RG0LD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_1RE---_0RC0LB_1LG0RD_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RF1LD_1RE0RD_0RA0LA_0RG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LF1RD_1LE0LD_0LA0RA_0LG1LD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_04 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RF_1RG0LE_1LA1LE_1RD0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LF_1LG0RE_1RA1RE_1LD0LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_05 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RC_1LF0LE_0RF1LE_0LD1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LC_1RF0RE_0LF1RE_0RD1LA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5661_06 : ~halts (TM_from_str "1RB0LC_0LC---_---0RD_1RE1RD_1LF1LC_0LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_---0LD_1LE1LD_1RF1RC_0RA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_07 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LE1LD_1LC1LA_1LA0RG_0RC1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_1RE1RD_1RC1RA_1RA0LG_0LC1LF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_08 : ~halts (TM_from_str "1RB0LC_0LC1LA_1RD1LB_1RE---_1LG1RF_1RC0RB_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RA_1LD1RB_1LE---_1RG1LF_1LC0LB_0LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_09 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1LA_0RE0LB_1RF1RE_1LC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1RA_0LE0RB_1LF1LE_1RC1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_10 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LF_0RE0RG_1LF1RF_1LG0RA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RF_0LE0LG_1RF1LF_1RG0LA_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LE_1RE---_0LF0LB_0LG1RA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB1RE_1LE---_0RF0RB_0RG1LA_0LB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RC1LD_1RB0LF_1RD1RA_0RG1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LC1RD_1LB0RF_1LD1LA_0LG1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_13 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0RE_1LF1RE_1RC0LD_---1LG_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA0LE_1RF1LE_1LC0RD_---1RG_1RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LE_1RA0RF_0RD0LG_1RB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RD0RE_1LA0LF_0LD0RG_1LB1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_15 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RF1LD_0RB0LG_1RC---_1RA1RF_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_0LF1RD_0LB0RG_1LC---_1LA1LF_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_16 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE1LD_0LB1LA_0RF---_1LC1RF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE1RD_0RB1RA_0LF---_1RC1LF_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_17 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_1LE1LG_0LF---_1RC0RC_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LA1RD_1RE1RG_0RF---_1LC0LC_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_18 : ~halts (TM_from_str "1RB0LC_1LC1RC_1RG0LD_0RE0LC_0LF0RF_1LD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LC_1LG0RD_0LE0RC_0RF0LF_1RD1LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_19 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RG0LD_1LA---_0LF0RA_0LB1LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LG0RD_1RA---_0RF0LA_0RB1RG_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_20 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LA0RB_1LE1RB_---1LF_1LG1RB_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RA0LB_1RE1LB_---1RF_1RG1LB_1LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_21 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD1LE_0LB---_0RE1LF_0RG1LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1LD1RE_0RB---_0LE1RF_0LG1RB_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_22 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD0RA_1RB0LE_---0LF_1LG1LE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD0LA_1LB0RE_---0RF_1RG1RE_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_23 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1LE0LD_0LA0LF_---0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LA_1RE0RD_0RA0RF_---0RE_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5661_24 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RA1LA_0LG1LE_0LF1LC_0RG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0LA1RA_0RG1RE_0RF1RC_0LG---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
