(* CTL7D_784.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 784) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_00 : ~halts (TM_from_str "1RB0LD_1RC0RC_1RD1LF_1LE0LG_1RF1LE_1LG0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1LD1RF_1RE0RG_1LF1RE_1RG0LE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_0RD1LE_1LE1RB_1RF0LG_---1LC_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0LD1RE_1RE1LB_1LF0RG_---1RC_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LF_0LC0LD_0RA1RA_1RA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RF_0RC0RD_0LA1LA_1LA0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RC_1LF1LE_1RC1LA_1LA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LC_1RF1RE_1LC1RA_1RA0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD0RF_1LA1LB_1RG1LB_1LD1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD0LF_1RA1RB_1LG1RB_1RD1LB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1RE_1LD0LC_0LF---_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD1LE_1RD0RC_0RF---_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RF_0LF1LE_0LA1LC_0RA1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LF_0RF1RE_0RA1RC_0LA1LE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_07 : ~halts (TM_from_str "1RB0LD_1RC1LA_0RD1LB_1LE0LG_1RF1LE_1LC0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RA_0LD1RB_1RE0RG_1LF1RE_1RC0LE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LD0RB_1RB0LE_1LF1LA_---0LG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1RD0LB_1LB0RE_1RF1RA_---0RG_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_784_09 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0RE1LD_0LA0LB_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0LE1RD_0RA0RB_1LG1RF_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_10 : ~halts (TM_from_str "1RB0LD_1RC1LC_1RD0RG_1LE1RF_1LC1LE_0RA0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1LD0LG_1RE1LF_1RC1RE_0LA0LB_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_11 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0RC_1LE0RB_0LF---_1LA1LG_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_0LD0LC_1RE0LB_0RF---_1RA1RG_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_12 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA---_1RF0LE_0LB1LD_0RG0LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA---_1LF0RE_0RB1RD_0LG0RG_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_1RA0LA_1RF---_1RG0RF_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD0LE_1LA0RA_1LF---_1LG0LF_0RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1RA0LA_1RF0RG_1RB1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1LA0RA_1LF0LG_1LB1LC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_15 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1LB1RC_1RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1RB1LC_1LE1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_16 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1RB1RC_1RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1LB1LC_1LE0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_17 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1RB1RC_1RE0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1LB1LC_1LE0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_18 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LD0LA_0RE0LE_1LG0RF_1RB---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RD0RA_0LE0RE_1RG0LF_1LB---_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LD1LD_1RA1LC_1RF0RA_---0RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RD1RD_1LA1RC_1LF0LA_---0LG_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_20 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RE_1LA1LC_---0RA_1LA0RG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1LE_1RA1RC_---0LA_1RA0LG_1RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_21 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD---_1RE1LD_0RB0RF_0LF1LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD---_1LE1RD_0LB0LF_0RF1RA_1RF0LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_22 : ~halts (TM_from_str "1RB0LE_0LB1LC_1RD1LC_1LE0RC_0RB1LF_1LG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1RC_1LD1RC_1RE0LC_0LB1RF_1RG0RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_23 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RF_1RA0LA_0RG1RA_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LF_1LA0RA_0LG1LA_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_784_24 : ~halts (TM_from_str "1RB0LE_0LC0LD_0LE1LD_1LB0RF_1RF1LB_1RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RD_0RE1RD_1RB0LF_1LF1RB_1LA0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
