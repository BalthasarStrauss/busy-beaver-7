(* CTL7D_1329.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1329) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_1RE0LD_1RB1RG_0LE1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD1RA_1LE0RD_1LB1LG_0RE1RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_01 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE1RB_1RA---_0LD0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE1LB_1LA---_0RD0RG_1LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_1LB0LD_0RD1LA_---0LG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_1RB0RD_0LD1RA_---0RG_1RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LD1RC_1RA0RE_---1LC_1RD0LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RD1LC_1LA0LE_---1RC_1LD0RG_1RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_04 : ~halts (TM_from_str "1RB0LF_1LC1LA_0LD0LC_1RD0RE_1LF1RE_1LG1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_0RD0RC_1LD0LE_1RF1LE_1RG1RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_05 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD0LC_1RD0RE_1LF1RE_0LG1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_1LD0RC_1LD0LE_1RF1LE_0RG1RB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_06 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RD0LB_1RE1RD_0LA0RC_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1LD0RB_1LE1LD_0RA0LC_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_07 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RD0LB_1RE1RD_1LA0RC_---1LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1LD0RB_1LE1LD_1RA0LC_---1RG_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_08 : ~halts (TM_from_str "1RB0LF_1LC1LF_1LA0RD_0RA1RE_1LB0LC_1LE1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RF_1RA0LD_0LA1LE_1RB0RC_1RE1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1329_09 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LA1RD_1RB1LE_---0RB_0LG0LE_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RA1LD_1LB1RE_---0LB_0RG0RE_1LD1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_10 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RE1LA_1RE1RC_1RA1RB_0LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LE1RA_1LE1LC_1LA1LB_0RA0RG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1LD_1RC1LA_0RA1RB_1LG0LC_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---1RD_1LC1RA_0LA1LB_1RG0RC_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_12 : ~halts (TM_from_str "1RB0LF_1LC1RF_---1LD_0LE1RE_0RA0LC_0RD0RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_---1RD_0RE1LE_0LA0RC_0LD0LG_1RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_13 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LE0LD_0RE0RC_0LF1RE_1RA1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0RE0RD_0LE0LC_0RF1LE_1LA1RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_14 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_1LC0LC_1RA0RF_1LG1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE0RD_1RC0RC_1LA0LF_1RG1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_15 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LA_1RE0RG_1LF0LA_0RE1LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RA_1LE0LG_1RF0RA_0LE1RD_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_16 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RG_1LE0RF_1RG1LF_0LE0RA_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LG_1RE0LF_1LG1RF_0RE0LA_0LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_17 : ~halts (TM_from_str "1RB0LF_1RC0LB_0RD0RF_0RE---_1LE1RF_1RB1RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_0LD0LF_0LE---_1RE1LF_1LB1LG_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_18 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA0LC_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA0RC_0LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RG_1RE---_1LF0LA_1LA1LE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LG_1LE---_1RF0RA_1RA1RE_1RE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1329_20 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RB_1RE0RG_1LA0RF_1LA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD1LB_1LE0LG_1RA0LF_1RA0RF_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_21 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD0RA_1LA0LE_1LA0LB_1LD0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD0LA_1RA0RE_1RA0RB_1RD0RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_22 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RF_1LA0LB_1LD0RA_0RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LF_1RA0RB_1RD0LA_0LG1LE_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_23 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD1RG_1LE1RA_0LF---_1RC0LA_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_0LD1LG_1RE1LA_0RF---_1LC0RA_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1329_24 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD1RG_1LC0RE_1LF1RB_1LA0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD1LG_1RC0LE_1RF1LB_1RA0RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
