(* CTL7D_6119.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6119) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_00 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LF1LD_0RA0LB_1LC0RE_0LD0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RF1RD_0LA0RB_1RC0LE_0RD0RG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6119_01 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA0LG_0RA0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA0RG_0LA0LB_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_02 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RE0LD_1LC0RG_1LF0RA_---1LD_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0LE0RD_1RC0LG_1RF0LA_---1RD_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_03 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RD0LD_0RE1LG_1RF0LE_1LA0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0LD0RD_0LE1RG_1LF0RE_1RA0RC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_04 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RB0LD_1RC1LF_1LD---_0RA0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LB0RD_1LC1RF_1RD---_0LA0RG_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_05 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RB0LD_1RE1LF_1LD---_0RA0LG_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LB0RD_1LE1RF_1RD---_0LA0RG_1LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_06 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RD0LC_1LE---_0LB1LF_1LG0RA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LD0RC_1RE---_0RB1RF_1RG0LA_0LB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6119_07 : ~halts (TM_from_str "1RB1RA_1RC0LB_1LD1RG_0RF0LE_---0LF_1LC0RA_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_1RD1LG_0LF0RE_---0RF_1RC0LA_1LF0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_08 : ~halts (TM_from_str "1RB1RA_1RC1LE_1LD1RF_1LE1RD_---1LF_1LG0RC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RE_1RD1LF_1RE1LD_---1RF_1RG0LC_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_09 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0RB_0LA1LE_---0LF_1LG1LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1RD0LB_0RA1RE_---0RF_1RG1RF_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_10 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_0RE1LF_0LC1RA_0RA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE1RD_0LE1RF_0RC1LA_0LA1RG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_11 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_1RB0LG_0LC1LF_1RF0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE1RD_1LB0RG_0RC1RF_1LF0LA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_12 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RE0LD_1LB1LF_0RA1RB_---0LG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_0LE0RD_1RB1RF_0LA1LB_---0RG_1RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_13 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_0RF0LE_0RD1LB_1RC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_0LF0RE_0LD1RB_1LC1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_14 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD1RB_1LE1LC_0LG0LF_1RA0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD1LB_1RE1RC_0RG0RF_1LA0LF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_15 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RA_1LF1LE_0RG0LC_1RA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0LA_1RF1RE_0LG0RC_1LA0RE_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_16 : ~halts (TM_from_str "1RB1RB_1RC1RG_1RD0RG_1RE0RA_1LF0LE_0LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1LD0LG_1LE0LA_1RF0RE_0RB0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_17 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RC_0LE0LD_1LF1RG_1LG0RF_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD0LC_0RE0RD_1RF1LG_1RG0LF_1LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_18 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD---_0LE1RA_1LF0LG_0RB0LE_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD---_0RE1LA_1RF0RG_0LB0RE_1RG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_19 : ~halts (TM_from_str "1RB1RC_0LC---_1LE1RD_1RC0RD_1LF1LC_0LB1LG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RE1LD_1LC0LD_1RF1RC_0RB1RG_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_20 : ~halts (TM_from_str "1RB1RC_0LC0RC_1LF1RD_1RE0LG_1LE1RA_---0LA_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LC_1RF1LD_1LE0RG_1RE1LA_---0RA_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_21 : ~halts (TM_from_str "1RB1RC_0LC1RE_1LG1RD_1LE---_1LF0LF_0RB0RA_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LE_1RG1LD_1RE---_1RF0RF_0LB0LA_0RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_22 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD0RB_0LD1RA_1LF---_0LG0RC_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LE_1RD0LB_0RD1LA_1RF---_0RG0LC_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_23 : ~halts (TM_from_str "1RB1RC_1LA1LD_---0RD_0LE1RF_1LF0LG_0RG0LB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RD_---0LD_0RE1LF_1RF0RG_0LG0RB_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6119_24 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0LD_1LE1LF_1RF1LG_1RG1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RE1RF_1LF1RG_1LG1RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
