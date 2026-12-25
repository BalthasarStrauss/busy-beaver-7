(* CTL7D_265.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 265) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_00 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB1LD_1LC0LB_1LD1RF_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB1RD_1RC0RB_1RD1LF_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_01 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0LC_1LE0LA_0RB0RG_1RE---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0RC_1RE0RA_0LB0LG_1LE---_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_02 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LF0LD_1LE1LG_1RB1LC_1RB0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RF0RD_1RE1RG_1LB1RC_1LB0LA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_03 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA0RD_0LB1LE_1LD0LG_1RB1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA0LD_0RB1RE_1RD0RG_1LB1LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LE1LA_1LA0RG_0RB1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_0RE1RA_1RA0LG_0LB1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_265_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE1RD_1RG0RC_1LA0LA_---0RC_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE1LD_1LG0LC_1RA0RA_---0LC_0LA1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG1LD_0LE0LD_1LA0RB_0RA0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RG1RD_0RE0RD_1RA0LB_0LA0LF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD0LD_1RE1LD_1LA0RA_1RC0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LD0RD_1LE1RD_1RA0LA_1LC0LG_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_08 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD0LD_1RE1LD_1LA0RA_1RC1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LD0RD_1LE1RD_1RA0LA_1LC1LG_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_09 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE0LD_0LC1LC_1RA0RG_1RE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE0RD_0RC1RC_1LA0LG_1LE0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE0LD_0LE0RA_1RA0LA_1LD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE0RD_0RE0LA_1LA0RA_1RD0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_11 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RE0LD_0LC0RF_1RF1LD_1LB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_0LE0RD_0RC0LF_1LF1RD_1RB1LE_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_12 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE0RD_0RF1RC_0LA0LC_1LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE0LD_0LF1LC_0RA0RC_1RG1RA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_13 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE0RD_0RF1RC_0LA1RF_1LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE0LD_0LF1LC_0RA1LF_1RG1RA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_14 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF0LD_0LE0LA_0RF1LD_0RB---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RF0RD_0RE0RA_0LF1RD_0LB---_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_15 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF0RD_1LF1LE_0LD---_1LA1LF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RF0LD_1RF1RE_0RD---_1RA1RF_1LA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_16 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE1LD_0LC1LF_0RA---_0RC0LA_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE1RD_0RC1RF_0LA---_0LC0RA_0RC1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_17 : ~halts (TM_from_str "1RB0LC_1LC1LA_0LG0RD_1RC0RE_1RF---_1RD0RA_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RA_0RG0LD_1LC0LE_1LF---_1LD0LA_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_18 : ~halts (TM_from_str "1RB0LC_1LC1LA_1RD0LB_0LE1RE_0RC0RF_1RG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RA_1LD0RB_0RE1LE_0LC0LF_1LG---_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_19 : ~halts (TM_from_str "1RB0LC_1LC1LA_1RD0LB_0RF0RE_1RC1LD_0LA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RA_1LD0RB_0LF0LE_1LC1RD_0RA1LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_20 : ~halts (TM_from_str "1RB0LC_1LC1LA_1RD0LB_1RB0RE_1RF---_1RG1RA_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RA_1LD0RB_1LB0LE_1LF---_1LG1LA_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_21 : ~halts (TM_from_str "1RB0LC_1LC1LB_1LD0LB_1RE0RA_---1RF_0RC1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1RD0RB_1LE0LA_---1LF_0LC1LG_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_22 : ~halts (TM_from_str "1RB0LC_1LC1LB_1LE0RD_0RF1RC_0LA0LC_1LA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1RE0LD_0LF1LC_0RA0RC_1RA0LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_23 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RE1LD_1RB0LD_1RA1RF_1RG0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LE1RD_1LB0RD_1LA1LF_1LG0LE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_265_24 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RE1LD_1RB0LD_1RA1RF_1RG0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LE1RD_1LB0RD_1LA1LF_1LG0LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
