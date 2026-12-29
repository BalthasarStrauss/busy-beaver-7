(* CTL7D_6364.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6364) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_00 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RD_0RB0LE_1LF1LA_1RB0LG_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1LD_0LB0RE_1RF1RA_1LB0RG_0RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_01 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LE_0LD1RA_0RB1LF_0LG0RC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RE_0RD1LA_0LB1RF_0RG0LC_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_02 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0RC_1LD1LE_1LF1LB_0LG0LA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD0LC_1RD1RE_1RF1RB_0RG0RA_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_03 : ~halts (TM_from_str "1RB---_1LC0RB_1LE1LD_1RE1RA_0LC0LF_1LG0RA_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE1RD_1LE1LA_0RC0RF_1RG0LA_1LF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_04 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1LD_1RE0RG_1LC0LF_0RA0LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1RD_1LE0LG_1RC0RF_0LA0RB_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_05 : ~halts (TM_from_str "1RB---_1RC0RD_1LD---_0RE0RB_1RF1LC_1LF0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD---_0LE0LB_1LF1RC_1RF0RG_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_06 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1LE_0LD1RA_1LF---_1LG0RB_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD1RE_0RD1LA_1RF---_1RG0LB_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_07 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD0RB_1LE---_0LE1RA_1LG0LC_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_0LD0LB_1RE---_0RE1LA_1RG0RC_1LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6364_08 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RE1LD_1LC0LA_1RF0RE_1RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_1LE1RD_1RC0RA_1LF0LE_1LA0LD_1RC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1RF_0RD1RF_1LG1RB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_0LE1LF_0LD1LF_1RG1LB_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1LB_1RG0RE_---1RC_0LC0LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1RB_1LG0LE_---1LC_0RC0RF_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_11 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0LG_1LA0RD_1LF---_0RA1RD_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0RG_1RA0LD_1RF---_0LA1LD_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA1RF_0LD0RA_0LA1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LG_1RA1LF_0RD0LA_0RA1LF_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_13 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_1LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LA0RD_1RA1RF_0RC0LA_1RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_14 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RB_0LF1LE_0LG1LA_---0LC_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD1LB_0RF1RE_0RG1RA_---0RC_0LG1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_15 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RG_1RA1LD_0RB1LE_0RA1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD0LG_1LA1RD_0LB1RE_0LA1LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_16 : ~halts (TM_from_str "1RB0LF_0RC0LD_0RD1RC_1LE0LB_1LF---_1LB1LG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_0LD1LC_1RE0RB_1RF---_1RB1RG_0LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_17 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RF1LD_0LE1RA_0RC0LF_1RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_0LF1RD_0RE1LA_0LC0RF_1LG0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_18 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0RC_0RE0LD_1LE1LA_0RF1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0LC_0LE0RD_1RE1RA_0LF1LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_19 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RB_0RB0LE_1LA1LA_0LD1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LB_0LB0RE_1RA1RA_0RD1RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6364_20 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD1RC_1LE1LA_0RC0LF_0LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LD1LC_1RE1RA_0LC0RF_0RA0RE_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6364_21 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD0LF_1LB0RF_1LC0RA_0LB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD0RF_1RB0LF_1RC0LA_0RB1LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_22 : ~halts (TM_from_str "1RB0RA_1LC1LD_1LA0LD_1LE1RG_1LF---_0LC0LE_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_1RA0RD_1RE1LG_1RF---_0RC0RE_0RG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_23 : ~halts (TM_from_str "1RB0RA_1RC1LA_1LD1RA_1LF0LE_1RD0LD_1LG0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RA_1RD1LA_1RF0RE_1LD0RD_1RG0RA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6364_24 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RC_0LE1LF_---1LF_0LA0LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LC_0RE1RF_---1RF_0RA0RG_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
