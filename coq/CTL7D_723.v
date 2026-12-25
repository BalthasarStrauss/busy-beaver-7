(* CTL7D_723.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 723) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_00 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD1LE_1LE1RG_1RF0LD_---1RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_0LD1RE_1RE1LG_1LF0RD_---1LA_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_01 : ~halts (TM_from_str "1RB0LC_1LA1LD_1RD0LA_1RB0RE_0LE1RF_1RG---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1LD0RA_1LB0LE_0RE1LF_1LG---_1LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_02 : ~halts (TM_from_str "1RB0LC_1LA1LD_1RD1LD_1LE1RF_0LA0LB_0RG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1LD1RD_1RE1LF_0RA0RB_0LG0LC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_03 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0LA_1LB---_1RG1RF_0RB0RE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0RA_1RB---_1LG1LF_0LB0LE_0LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_04 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0LG_0LB1LB_1RF1RD_1LD0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0RG_0RB1RB_1LF1LD_1RD0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_05 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RA0LD_1RE1LC_1RF1RB_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LA0RD_1LE1RC_1LF1LB_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_1RD1RE_0RA1RG_1LC0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RF_1LD1LE_0LA1LG_1RC0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LE_1LC0RF_1RC1RD_0RG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RE_1RC0LF_1LC1LD_0LG1LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB---_0RF0RF_1RG1RB_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB---_0LF0LF_1LG1LB_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB1RD_0RF0RG_1RD1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB1LD_0LF0LG_1LD1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LG_0LE0LD_1RE0RA_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RG_0RE0RD_1LE0LA_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_11 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_1RE---_1RA0LF_0RG0RC_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_1LE---_1LA0RF_0LG0LC_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_12 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1LA0LA_0RB1LG_1RG---_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF0RD_1RA0RA_0LB1RG_1LG---_0LD1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LC_0LE1LG_1LA0LC_0RB0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RD1RC_0RE1RG_1RA0RC_0LB0LD_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_14 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1LB1LA_1LA1LG_0RB1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1RB1RA_1RA1RG_0LB1RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_723_15 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RD1LC_0RA1LE_1LF1LD_1RG1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LD1RC_0LA1RE_1RF1RD_1LG1RA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_16 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RE1LD_0LB1LF_1RG1RF_1RE1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LE1RD_0RB1RF_1LG1LF_1LE1LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_17 : ~halts (TM_from_str "1RB0LC_1LC1RB_---1LD_1LE1LA_0LF0LE_1RF0RG_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_---1RD_1RE1RA_0RF0RE_1LF0LG_1RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_18 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LF1LD_1LE1LF_1RB1LA_1RG1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RF1RD_1RE1RF_1LB1RA_1LG1LE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_19 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_0RE0RA_1RE0RF_0RG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_0LE0LA_1LE0LF_0LG0RB_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_20 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0RD0RA_1RB1RF_1RG---_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_0LD0LA_1LB1LF_1LG---_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_21 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD0LD_1LA0RF_0RA1RE_1LG1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD0RD_1RA0LF_0LA1LE_1RG1RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_22 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RA1LD_0LE1LA_1LB1LE_0RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LA1RD_0RE1RA_1RB1RE_0LG1LB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_23 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0LB_1RE0LA_1RG0RF_1RD0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0RB_1LE0RA_1LG0LF_1LD0LC_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_723_24 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LB0RF_0LB0LF_0LA1RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0LD1RE_1RB0LF_0RB0RF_0RA1LG_1RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
