(* CTL7D_4270.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4270) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RG0LD_1RA1LD_1RF---_0RD1RG_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LG0RD_1LA1RD_1LF---_0LD1LG_1LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_01 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LE0LD_0LC0RD_1RB---_0RG1RA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RE0RD_0RC0LD_1LB---_0LG1LA_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4270_02 : ~halts (TM_from_str "1RB0LA_1LC1RC_1LA1RD_1RE0RB_1RF1LG_1LE---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LC_1RA1LD_1LE0LB_1LF1RG_1RE---_0RA0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_03 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RD0LC_1LB0RB_1RA1LF_---0LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LD0RC_1RB0LB_1LA1RF_---0RG_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_04 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1LE_1RF0LC_1RF0LA_1RB0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD1RE_1LF0RC_1LF0RA_1LB0LD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_05 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RB1LD_1LC1LA_---1LF_0RG0LB_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RE_1LB1RD_1RC1RA_---1RF_0LG0RB_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_06 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RF0LD_1LE---_1LC0LE_0RG0RC_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1LF0RD_1RE---_1RC0RE_0LG0LC_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_07 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1LE1RF_1LA0LF_0RE1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1RE1LF_1RA0RF_0LE1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_08 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_09 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LC0LD_0RE0LE_1LF1RG_1LD---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RC0RD_0LE0RE_1RF1LG_1RD---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_10 : ~halts (TM_from_str "1RB0LB_1LB0RC_1RG1LD_0LE0LD_1RF0LC_1RA---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RB0LC_1LG1RD_0RE0RD_1LF0RC_1LA---_0LD0LF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_11 : ~halts (TM_from_str "1RB0LB_1LC0LF_0LA1RD_1LF0RE_0RD0RA_0LG0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_0RA1LD_1RF0LE_0LD0LA_0RG0LC_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_12 : ~halts (TM_from_str "1RB0LB_1LC1LG_---0LD_0LE0LD_1RE0RF_1LB1RF_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_---0RD_0RE0RD_1LE0LF_1RB1LF_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_13 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LC0RD_1RA0LE_0RF0LD_1LD1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_0RC0LD_1LA0RE_0LF0RD_1RD1LC_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_14 : ~halts (TM_from_str "1RB0LB_1RC0LA_1LB1RD_0RE---_1RF0RF_0RG1RB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1RB1LD_0LE---_1LF0LF_0LG1LB_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_15 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_0LB1LB_1RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_0RB1RB_1LG1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4270_16 : ~halts (TM_from_str "1RB0LB_1RC0LC_0LD0RG_0RF0LE_1LF1RE_1LA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_0RD0LG_0LF0RE_1RF1LE_1RA0RB_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_17 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD1LA_0RA1LE_1RG0LF_1LG---_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_0RD1RA_0LA1RE_1LG0RF_1RG---_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_18 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0LC_1LE1RD_1LG1LF_---1RA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0RC_1RE1LD_1RG1RF_---1LA_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_19 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD1RA_---0LE_1LG1LA_1RD0RC_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD1LA_---0RE_1RG1RA_1LD0LC_1RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_20 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LA1RA_1LE0LG_0LF1LD_0RA---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0RA1LA_1RE0RG_0RF1RD_0LA---_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_21 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_1RB1LC_1RF0RB_0RA1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_1LB1RC_1LF0LB_0LA1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_22 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0LF_0RE1RG_0LE0RF_1LC1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA0RF_0LE1LG_0RE0LF_1RC1RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_23 : ~halts (TM_from_str "1RB0LC_0LB1RC_1RD0LA_0RE1RF_1LE1RA_0RC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_1LD0RA_0LE1LF_1RE1LA_0LC1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4270_24 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LF1LD_1RE1LA_1LC1RE_1RC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1RF1RD_1LE1RA_1RC1LE_1LC1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
