(* CTL7D_5992.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5992) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_00 : ~halts (TM_from_str "1RB---_1LC0RF_0RE1LD_1LE0LC_1LA1LG_1LC1RF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LE1RD_1RE0RC_1RA1RG_1RC1LF_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_01 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LC_0RE1LF_0RA1RE_1LD0LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD0RC_0LE1RF_0LA1LE_1RD0RG_0RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_02 : ~halts (TM_from_str "1RB---_1LC1LE_0RD1RC_1LA0LB_1RF0RE_1LG1LF_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0LD1LC_1RA0RB_1LF0LE_1RG1RF_0RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_03 : ~halts (TM_from_str "1RB---_1LC1LE_0RF1LD_1LA1LB_1RF0LC_0RG0RE_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0LF1RD_1RA1RB_1LF0RC_0LG0LE_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_04 : ~halts (TM_from_str "1RB---_1LC1RB_0RF1LD_0LE1LG_0LF0RB_0RB1LA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF1RD_0RE1RG_0RF0LB_0LB1RA_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_05 : ~halts (TM_from_str "1RB---_1LC1RB_0RG1LD_1LE0LC_0LF0LG_1LC1LA_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LG1RD_1RE0RC_0RF0RG_1RC1RA_1LG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_06 : ~halts (TM_from_str "1RB---_1LC1RB_1RB1LD_1LE1LG_0LF0RB_1LA0RE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LB1RD_1RE1RG_0RF0LB_1RA0LE_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_07 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LC_1RE1LD_1RA1RF_1RA1LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0RC_1LE1RD_1LA1LF_1LA1RG_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_08 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RC_1LF1LB_0RB0LA_0LD1LG_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LC_1RF1RB_0LB0RA_0RD1RG_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_09 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1LE1RD_1LF0RG_0RA1LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1RE1LD_1RF0LG_0LA1RG_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_10 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RF_0RC0LE_1LD0LC_1RG1RA_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LF_0LC0RE_1RD0RC_1LG1LA_1LC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5992_11 : ~halts (TM_from_str "1RB0LA_0RC0RE_0LD1RE_1LA1LG_0RF---_1LG0RB_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_0RD1LE_1RA1RG_0LF---_1RG0LB_1LD1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_12 : ~halts (TM_from_str "1RB0LA_1LC0LD_0RE1LA_1LG1RE_1LD0RF_1LB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_0LE1RA_1RG1LE_1RD0LF_1RB1LF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_13 : ~halts (TM_from_str "1RB0LA_1LC0RA_1RD0LD_0LE0LG_0RF1LD_0RB---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LA_1LD0RD_0RE0RG_0LF1RD_0LB---_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_14 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC1LD_1LA1LF_0RC1RB_0LG1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC1RD_1RA1RF_0LC1LB_0RG1RF_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5992_15 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LC1RD_1LA0RE_0RB1RA_0LE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0RC1LD_1RA0LE_0LB1LA_0RE1LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_16 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD0RG_1LA0RE_0RF0RC_0RC---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD0LG_1RA0LE_0LF0LC_0LC---_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_17 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RC_0RB1LE_1LA1LG_1RD1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1LC_0LB1RE_1RA1RG_1LD1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_18 : ~halts (TM_from_str "1RB0LB_0LC1LD_0RE1LD_1LE0LG_0RF0LB_0RA1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RD_0LE1RD_1RE0RG_0LF0RB_0LA1LF_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_19 : ~halts (TM_from_str "1RB0LB_1LA1RC_0RD1LA_1LE0RC_0LF0RA_0LG0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1LC_0LD1RA_1RE0LC_0RF0LA_0RG0RE_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5992_20 : ~halts (TM_from_str "1RB0LB_1LC0LF_---0LD_0RE0RA_0RF1RE_1LF0LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_---0RD_0LE0LA_0LF1LE_1RF0RG_1LD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_21 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RF1LD_1RE0RD_0RA0LA_1RG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LF1RD_1LE0LD_0LA0RA_1LG1LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_22 : ~halts (TM_from_str "1RB0LB_1LC1LF_0RE1RD_1RE0RB_1LB0RD_0LG1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_0LE1LD_1LE0LB_1RB0LD_0RG1RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_23 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RE_---0LA_1RB1LE_0RG1LF_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1RD0LE_---0RA_1LB1RE_0LG1RF_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5992_24 : ~halts (TM_from_str "1RB0LC_0LC1LF_1RA0RD_0RE0LB_1LA1RE_---1LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RF_1LA0LD_0LE0RB_1RA1LE_---1RG_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
