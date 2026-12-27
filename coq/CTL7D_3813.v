(* CTL7D_3813.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3813) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_00 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0LD_1LA0RE_1RF---_1RB1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0RD_1RA0LE_1LF---_1LB1LG_0LB1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_01 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1RF_1LA0LE_0RD0LF_0RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD1LF_1RA0RE_0LD0RF_0LC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_02 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1RG_1LA0LD_0RF---_1LB1RB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD1LG_1RA0RD_0LF---_1RB1LB_1LA1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_03 : ~halts (TM_from_str "1RB0LB_1RC0RG_0RD1RA_0RE---_1LF1RG_0LG1LB_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_0LD1LA_0LE---_1RF1LG_0RG1RB_1LE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_04 : ~halts (TM_from_str "1RB0LB_1RC1LA_0RD0RC_1LE0LF_0RB0RD_1LF1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_0LD0LC_1RE0RF_0LB0LD_1RF1RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_05 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD---_1RF0LE_1RG0LD_0LA1RA_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD---_1LF0RE_1LG0RD_0RA1LA_1LG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_06 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0RD_1RF1LE_1RF1RB_---0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0LD_1LF1RE_1LF1LB_---0LG_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_07 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RG_0RF0LE_1LB0LD_0LG---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LG_0LF0RE_1RB0RD_0RG---_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_08 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RG_0RF0LE_1RB0LD_1LE---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LG_0LF0RE_1LB0RD_1RE---_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_09 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD0RG_1LA0LE_0LC1LD_0RA0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_0RD0LG_1RA0RE_0RC1RD_0LA0LD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_10 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0RF_1RE---_0RF0RA_1LB0RG_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA0LF_1LE---_0LF0LA_1RB0LG_1RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_11 : ~halts (TM_from_str "1RB0LC_0LC0RE_1RG1LD_1LA0LB_1RC1RF_0RB---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_1LG1RD_1RA0RB_1LC1LF_0LB---_1LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_12 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RA1LD_0RE0LG_0RC1LA_1RE---_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_1LA1RD_0LE0RG_0LC1RA_1LE---_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_13 : ~halts (TM_from_str "1RB0LC_0LC1RE_---0LD_1LA1LD_1RF0LE_1RG1LD_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_---0RD_1RA1RD_1LF0RE_1LG1RD_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_14 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF0LB_1RG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF0RB_1LG---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_15 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RF_1LB0LD_0LD1LG_0RA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LF_1RB0RD_0RD1RG_0LA0LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_16 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LE_1LC1RD_1RF1LA_---0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1LD1RE_1RC1LD_1LF1RA_---0RG_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_17 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LC_1LA0RA_1RF0LB_0RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RC_1RA0LA_1LF0RB_0LD1LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_18 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1RG_0LE1LF_1LF0RC_1RB0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1LG_0RE1RF_1RF0LC_1LB0LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_19 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LD_1LE1LC_0RF1RA_---1RE_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_0RD1RD_1RE1RC_0LF1LA_---1LE_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_20 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LG_1RE0RF_1LF0LD_1RG1LF_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RG_1LE0LF_1RF0RD_1LG1RF_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3813_21 : ~halts (TM_from_str "1RB0LC_1LA0LD_0RD0RE_1LB1RC_1RD0LF_1LE1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_0LD0LE_1RB1LC_1LD0RF_1RE1RG_1RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_22 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD0LA_0LB1RF_0RD1LC_1RG---_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RE_0LD0RA_0RB1LF_0LD1RC_1LG---_0LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3813_23 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LF_1RE0RG_0RF0RB_1RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA1RF_1LE0LG_0LF0LB_1LA0RC_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3813_24 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_0RE1RF_1LE1LA_---1RE_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA1RG_0LE1LF_1RE1RA_---1LE_0LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
