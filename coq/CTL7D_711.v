(* CTL7D_711.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 711) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_00 : ~halts (TM_from_str "1RB0RF_1LC1LD_0RD1LB_1RG0RE_---1RA_0RC1LD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_0LD1RB_1LG0LE_---1LA_0LC1RD_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_01 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LD0LB_0LE0RA_1RC0LG_1RD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1RD0RB_0RE0LA_1LC0RG_1LD0RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_02 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LD0LB_1RE1LC_0RC0RA_0RG0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1RD0RB_1LE1RC_0LC0LA_0LG0RE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_03 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LE0LD_1LA1LB_0LF---_1RG1RF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1RE0RD_1RA1RB_0RF---_1LG1LF_1LA0RB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_04 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LE1LA_1LC0LD_1RF1LG_1RC1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1RE1RA_1RC0RD_1LF1RG_1LC1LA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_05 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LE1LA_1LC0LD_1RF1LG_1RC1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1RE1RA_1RC0RD_1LF1RG_1LC1LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_711_06 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LF1RB_0LB1LE_1LD---_1RA1RG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1RF1LB_0RB1RE_1RD---_1LA1LG_0LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_07 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_0LC0RE_0RA1LB_1RC0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LD0RB_0RC0LE_0LA1RB_1LC0LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_08 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RE0LD_0LB1LC_1RA0RC_1RB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LE0RD_0RB1RC_1LA0LC_1LB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_09 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RE0RD_1LF0LB_1LD1LE_1RG0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LE0LD_1RF0RB_1RD1RE_1LG0LC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_10 : ~halts (TM_from_str "1RB0RF_1LC1LE_---0LD_1LA1LD_1RA1RE_1RG0LD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_---0RD_1RA1RD_1LA1LE_1LG0RD_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_11 : ~halts (TM_from_str "1RB0RF_1LC1LE_---0LD_1RE0LG_0RF0LA_1LA1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_---0RD_1LE0RG_0LF0RA_1RA1LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_12 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0LB_0RA1LF_1LG0RD_1RA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0RB_0LA1RF_1RG0LD_1LA0RE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_13 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0LB_0RD1LA_1LG1RA_1RA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0RB_0LD1RA_1RG1LA_1LA0RE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_14 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RD0LB_1LA1RC_0LC1RA_0LG1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0LD0RB_1RA1LC_0RC1LA_0RG1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_15 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LA0LD_1LB0LG_0LF0RA_1RE1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RA0RD_1RB0RG_0RF0LA_1LE1LA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_16 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD0LB_1RE0LB_0LG0LA_1RA0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD0RB_1LE0RB_0RG0RA_1LA0RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_17 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD0LD_1RA1RA_0LB1LB_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD0RD_1LA1LA_0RB1RB_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_711_18 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LF1LD_1LE---_0LB1LD_1RA1RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RF1RD_1RE---_0RB1RD_1LA1LG_1RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_19 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE0LG_1LB0RF_0RC0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE0RG_1RB0LF_0LC0RF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_711_20 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA1LD_1LE---_0LB1LD_1RA1RG_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA1RD_1RE---_0RB1RD_1LA1LG_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_711_21 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA1LD_1LE---_0LB1LD_1RA1RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA1RD_1RE---_0RB1RD_1LA1LG_1RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_22 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA1RD_1RA0LB_1RC1LB_1RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA1LD_1LA0RB_1LC1RB_1LG1LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_23 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA1RD_1RA0LB_1RF1LB_0RG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA1LD_1LA0RB_1LF1RB_0LG1LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_711_24 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RD0LB_---1LB_1RA0LB_1LC1RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LD0RB_---1RB_1LA0RB_1RC1LG_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
