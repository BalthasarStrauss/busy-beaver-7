(* CTL7D_6332.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6332) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_00 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LE0LD_1LA1LF_---0LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RE0RD_1RA1RF_---0RG_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_01 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RE1LD_1LB1LG_0LD0RA_---1RA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1LE1RD_1RB1RG_0RD0LA_---1LA_0LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_02 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LD0RF_0LG1LE_1RD0LA_1RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RD0LF_0RG1RE_1LD0RA_1LB1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_03 : ~halts (TM_from_str "1RB1LC_1RC0LG_0RD1RC_0RE0RD_1RF1LG_1LG---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_0LD1LC_0LE0LD_1LF1RG_1RG---_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6332_04 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RB_0LF1LE_0LE0RA_1LA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_1RD0LB_0RF1RE_0RE0LA_1RA1RG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_05 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD0RF_1LE0RC_0RC0LF_1LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD0LF_1RE0LC_0LC0RF_1RA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_06 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA1RD_1LE0RB_1RD0LF_0LG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA1LD_1RE0LB_1LD0RF_0RG---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0RA_0LB1LG_0RC0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0LA_0RB1RG_0LC0LB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_08 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD0RA_1LB0LF_0LF---_1LG1LA_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD0LA_1RB0RF_0RF---_1RG1RA_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE0LD_0LB0LG_0LC0RB_1RA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LE0RD_0RB0RG_0RC0LB_1LA---_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_10 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RA_0RE0LD_1LF0LE_1LG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1LA_0LE0RD_1RF0RE_1RG---_0LB1LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6332_11 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1LD0RE_---1LF_0LA1RC_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD0LB_1RD0LE_---1RF_0RA1LC_1RG0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_12 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD1RD_1LE---_0LE1RA_0RB0RF_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD1LD_1RE---_0RE1LA_0LB0LF_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_13 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LE_1LE---_1LB0RA_0LF1RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RE_1RE---_1RB0LA_0RF1LA_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_14 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD0RC_0LA1LB_0RE0RD_0LG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD0LC_0RA1RB_0LE0LD_0RG0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_15 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1RE_1LD1LE_1LA0RC_0LB0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD1LE_1RD1RE_1RA0LC_0RB0RG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_16 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1RA_1LE0LG_---1LC_0RB0LD_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1LA_1RE0RG_---1RC_0LB0RD_1RB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_17 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD---_1LD0RB_0LE1RA_0RG0RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD---_1RD0LB_0RE1LA_0LG0LF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_18 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD0LF_0RE1LB_1LE0LA_1LE---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1LD0RF_0LE1RB_1RE0RA_1RE---_0RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_19 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD1LB_0RE0RC_1LF---_0LF1RG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_0LD1RB_0LE0LC_1RF---_0RF1LG_1LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_20 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RB_0RB0LE_1LA1LF_0LC---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0LB_0LB0RE_1RA1RF_0RC---_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_21 : ~halts (TM_from_str "1RB1LG_1RC1LA_0RD0RF_1LD0LE_0LE1RB_---0RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_0LD0LF_1RD0RE_0RE1LB_---0LG_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_22 : ~halts (TM_from_str "1RB1RA_1LC0RC_0LF0RD_1RB1LE_0LB---_1LG1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_0RF0LD_1LB1RE_0RB---_1RG1LF_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_23 : ~halts (TM_from_str "1RB1RA_1LC0RG_---1LD_1LE0LF_0RE1LF_0RA0LG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_---1RD_1RE0RF_0LE1RF_0LA0RG_1RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6332_24 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LD_0RE1LE_1LF0LA_0LG1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RD_0LE1RE_1RF0RA_0RG1RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
