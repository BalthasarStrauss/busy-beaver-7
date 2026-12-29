(* CTL7D_6597.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6597) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RD0LC_1LE0RB_0LB0LF_1RE1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1LD0RC_1RE0LB_0RB0RF_1LE1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RB1LD_0LC1LD_1RF1LA_0RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0LB1RD_0RC1RD_1LF1RA_0LG1LA_1LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_02 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1LC_0RE0LC_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD1RC_0LE0RC_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6597_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LA1RD_---1RE_0LA0RG_1LA0RC_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RA1LD_---1LE_0RA0LG_1RA0LC_1LB0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6597_04 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE0RF_1RF0LE_1LG0RD_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_---0RD_1RE0LF_1LF0RE_1RG0LD_0RD0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_05 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RB_---1LA_0RG1LF_1LG0RA_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LB_---1RA_0LG1RF_1RG0LA_1RB1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_06 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RA_1RE1LF_1RC0RE_0RF0LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LA_1LE1RF_1LC0LE_0LF0RG_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LA_0RE---_1RF1LF_0LA1RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA1RA_0LE---_1LF1RF_0RA1LG_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LA_1RE1RG_1RA0RF_1LB0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD1RA_1LE1LG_1LA0LF_1RB0LB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0RG_1RE---_0RF1RC_0LA1LA_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0LG_1LE---_0LF1LC_0RA1RA_0RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_10 : ~halts (TM_from_str "1RB0LC_1LC1LG_1RD1LB_---0RE_1RA0RF_1RB1LC_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_1LD1RB_---0LE_1LA0LF_1LB1RC_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_11 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0RD_1LA0LE_0RA0LF_1LG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD0LD_1RA0RE_0LA0RF_1RG---_1RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_12 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RC_0LE0RG_1LF0LC_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LC_0RE0LG_1RF0RC_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_13 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_14 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1RE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_15 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LE0RD_1LB0RC_1RD0LF_1LA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RG_1RE0LD_1RB0LC_1LD0RF_1RA0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_16 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA0LC_1RD0RF_0RG0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA0RC_1LD0LF_0LG0LD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_17 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LC_0RE---_1LF1RE_1LA0RG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD0RC_0LE---_1RF1LE_1RA0LG_0RA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_18 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RA_1LA0LE_1LF1LG_1RC0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LA_1RA0RE_1RF1RG_1LC0RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_19 : ~halts (TM_from_str "1RB0LE_1LC---_0RA0RD_1LF1RE_0LC1RC_1LG0RE_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LA0LD_1RF1LE_0RC1LC_1RG0LE_0RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_20 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_1LF1RE_0LA0RD_0LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LG_1RF1LE_0RA0LD_0RA0RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_21 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE1RE_0LA0RD_1RB---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE1LE_0RA0LD_1LB---_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_22 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RF_1RE0LB_1LF0LA_0RB0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LF_1LE0RB_1RF0RA_0LB0RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_23 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1LD_1LC0RB_1RG1RD_1LB---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA1RD_1RC0LB_1LG1LD_1RB---_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6597_24 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RD0LB_1RB0RE_0RC0LC_1LG0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LD0RB_1LB0LE_0LC0RC_1RG0LC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
