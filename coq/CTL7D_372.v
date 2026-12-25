(* CTL7D_372.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 372) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_372_00 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0RE_1RA1RD_0LB---_0RG1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0LE_1LA1LD_0RB---_0LG1LG_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LE_1LE---_0RF1RE_1LB0RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RE_1RE---_0LF1LE_1RB0LG_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LC_1RE1LA_---0RB_1LA1RG_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD1RC_1LE1RA_---0LB_1RA1LG_0RG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_03 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LA_0LE---_1RF1RB_1RB0RD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD0RA_0RE---_1LF1LB_1LB0LD_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_04 : ~halts (TM_from_str "1RB0LC_1LC---_1LD1RD_1RA1LE_1LG0RF_1RE0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RD1LD_1LA1RE_1RG0LF_1LE0RG_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_05 : ~halts (TM_from_str "1RB0LC_1LC0LA_1LD1LA_1RE0RC_0RF1RD_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RA_1RD1RA_1LE0LC_0LF1LD_0LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_372_06 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RE0LD_1LE0LC_1RF1LG_0RA0RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1LE0RD_1RE0RC_1LF1RG_0LA0LF_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_07 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LE1RD_---0RB_0LA0LF_1LG1RA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RE1LD_---0LB_0RA0RF_1RG1LA_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_372_08 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RF1LD_1LE1LF_0LF1LA_0RG---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LF1RD_1RE1RF_0RF1RA_0LG---_1RA1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_09 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RE0LD_1RA1LE_1LF0LA_1LA0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0LE0RD_1LA1RE_1RF0RA_1RA0RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_10 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LF0LD_1LE0RA_1RE1LA_0RD0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_1RF0RD_1RE0LA_1LE1RA_0LD0RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_11 : ~halts (TM_from_str "1RB0LC_1LC0RC_0RF1LD_0LE1RA_1LA1LG_0LB1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LC_0LF1RD_0RE1LA_1RA1RG_0RB1LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_12 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LA0LD_1RE0LG_0RF---_0LA0RD_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LC_1RA0RD_1LE0RG_0LF---_0RA0LD_0LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_13 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RB0RE_1RF0RG_0RC0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LB0LE_1LF0LG_0LC0RC_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LG0LD_0RA1LF_1RA0LF_1LE0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RG0RD_0LA1RF_1LA0RF_1RE0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_372_15 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LC_1LA0LD_1RF1LA_0RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD1RC_1RA0RD_1LF1RA_0LG0LA_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_16 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RG0LD_0LE1LA_1LF0RF_1LA1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LG0RD_0RE1RA_1RF0LF_1RA1LC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_17 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LG1LD_0LE0LD_1LA0RB_0RA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RG1RD_0RE0RD_1RA0LB_0LA0LF_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_18 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA1LD_0LE0RB_1LB---_0LA0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA1RD_0RE0LB_1RB---_0RA0LG_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_19 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LE1LA_1LA0LG_0RB1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_0RE1RA_1RA0RG_0LB1RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_20 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE1RD_1LG0LA_0LF1LE_1RA1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE1LD_1RG0RA_0RF1RE_1LA1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_372_21 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE0LD_0LE1LG_0RB1LA_0RA1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE0RD_0RE1RG_0LB1RA_0LA1LE_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_22 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_0LC1LC_0RA0RC_1RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE1RD_0RC1RC_0LA0LC_1LG0RE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_23 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LG1LD_1RE1LA_1LA0RF_0LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RG1RD_1LE1RA_1RA0LF_0RA1LE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_372_24 : ~halts (TM_from_str "1RB0LC_1LC1LB_0RE1LD_1RE0LA_1RG1RF_1RD1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_0LE1RD_1LE0RA_1LG1LF_1LD1LC_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
