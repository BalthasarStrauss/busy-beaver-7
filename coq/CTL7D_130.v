(* CTL7D_130.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 130) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_00 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD1LA_0RB1RE_1LG0LA_1RA0RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD1RA_0LB1LE_1RG0RA_1LA0LD_---0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_01 : ~halts (TM_from_str "1RB1LC_1LB1RC_0LD0LA_1RD0RE_1LF1RE_0RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LC_0RD0RA_1LD0LE_1RF1LE_0LA0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_02 : ~halts (TM_from_str "1RB1LC_1LC---_0RE1LD_0LC0LG_1RE1RF_0RA1LD_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0LE1RD_0RC0RG_1LE1LF_0LA1RD_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_03 : ~halts (TM_from_str "1RB1LC_1LC---_0RE1LD_0LC0LG_1RE1RF_0RA1LD_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0LE1RD_0RC0RG_1LE1LF_0LA1RD_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_04 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LG0LD_1RE0LB_1RF---_1RB0RE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_0RG0RD_1LE0RB_1LF---_1LB0LE_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_05 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LG0LD_1RE0LB_1RF---_1RB0RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_0RG0RD_1LE0RB_1LF---_1LB0LE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_06 : ~halts (TM_from_str "1RB1LC_1LC0LB_1RD1LA_0RE0RC_1RG1RF_0RB---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_1LD1RA_0LE0LC_1LG1LF_0LB---_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_07 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_1RG0RE_0LF0RA_1RA0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_1LG0LE_0RF0LA_1LA0LD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_08 : ~halts (TM_from_str "1RB1LC_1LC0RD_---1LA_1RE1RD_0LF0RG_0LG1LF_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_---1RA_1LE1LD_0RF0LG_0RG1RF_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_09 : ~halts (TM_from_str "1RB1LC_1LC0RD_---1LA_1RE1RD_1LF0RF_0LA1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_---1RA_1LE1LD_1RF0LF_0RA1RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_10 : ~halts (TM_from_str "1RB1LC_1LC0RD_---1LA_1RE1RD_1RF0RG_0LG1LF_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_---1RA_1LE1LD_1LF0LG_0RG1RF_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_11 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LA0LD_1LE0LA_0RB0RG_1RB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RA0RD_1RE0RA_0LB0LG_1LB1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_12 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LF0LD_0RE0LF_1RD0RG_0LD1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_0RF0RD_0LE0RF_1LD0LG_0RD1RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_13 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RE0LD_0RB0LF_0LF1RD_0LD1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_0LE0RD_0LB0RF_0RF1LD_0RD1RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_14 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_15 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RF0LD_1LE0LA_0RF1LC_---1RA_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_1LF0RD_1RE0RA_0LF1RC_---1LA_1LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_16 : ~halts (TM_from_str "1RB1LC_1LC1LD_1RE1LA_0LA0LB_---0RF_1RG0RC_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RD_1LE1RA_0RA0RB_---0LF_1LG0LC_1RB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_17 : ~halts (TM_from_str "1RB1LC_1LC1LF_0RD1LD_1LB1RE_1LD0RF_1LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RF_0LD1RD_1RB1LE_1RD0LF_1RG0LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_18 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RD0LB_1LB1RE_1RF0RG_1LA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RF_1LD0RB_1RB1LE_1LF0LG_1RA0LC_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_19 : ~halts (TM_from_str "1RB1LC_1LC1RB_0RF0LD_1LE0LG_0LB0RB_0RA1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0LF0RD_1RE0RG_0RB0LB_0LA1LC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_20 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF0RG_0LF0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF0LG_0RF0LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_21 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF0RG_0RA0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF0LG_0LA0LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_22 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF0RG_0RA0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF0LG_0LA0LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_23 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF0RG_0RC0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF0LG_0LC0LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_24 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF0RG_0RC0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF0LG_0LC0LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
