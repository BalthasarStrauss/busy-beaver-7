(* CTL7D_6116.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6116) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_00 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0RF_0LE0LD_1RA0LG_0RC0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0LF_0RE0RD_1LA0RG_0LC0LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_01 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_0LE0LF_1LF---_0RG1LA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RG1RD_0RE0RF_1RF---_0LG1RA_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_02 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RD_0RA0RB_0RF0RC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LD_0LA0LB_0LF0LC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_03 : ~halts (TM_from_str "1RB1LC_1RC0RF_0RD0RC_1LE1LG_0LE1RA_1LG1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_0LD0LC_1RE1RG_0RE1LA_1RG1RE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_04 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD0RA_0LE1LD_0LF0LD_0RF1LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0RD0LA_0RE1RD_0RF0RD_0LF1RB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_05 : ~halts (TM_from_str "1RB1LD_0LC0LG_---1LD_1LE1LA_1RF1LB_1RA1RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RG_---1RD_1RE1RA_1LF1RB_1LA1LG_1LF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_06 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RG_0RE0LF_1LE1RA_1RC0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LG_0LE0RF_1RE1LA_1LC0RA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_07 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC1LE_0LF0LA_0RG0RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RD_1RB1LC_1RC1RE_0RF0RA_0LG0LF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RE_1LB1LA_---0RF_1RG0LA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RA1LE_1RB1RA_---0LF_1LG0RA_0LC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA---_0RE0LD_1LC0RE_0RA1RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA---_0LE0RD_1RC0LE_0LA1LG_0RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RB_1RE1RD_0LF0LA_---0RC_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LB_1LE1LD_0RF0RA_---0LC_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_11 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LE_0RC0LG_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RE_0LC0RG_0LG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_12 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RG_0LC1RE_---0LF_0RB1LF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LG_0RC1LE_---0RF_0LB1RF_1RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LC_0LF0LE_1RB0RA_1RD1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RC_0RF0RE_1LB0LA_1LD1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_14 : ~halts (TM_from_str "1RB1LE_0LC1RB_1RD1RD_1LA0RD_0RC0LF_---1LG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LB_1LD1LD_1RA0LD_0LC0RF_---1RG_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6116_15 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RA_0LA0LC_1RF0LG_1LG1RE_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LA_0RA0RC_1LF0RG_1RG1LE_1LC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_16 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD0RD_1LA1RD_1LF1LG_0RD---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_0RD0LD_1RA1LD_1RF1RG_0LD---_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_17 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD---_1LA1LF_0LE1RA_1LC0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD---_1RA1RF_0RE1LA_1RC0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_18 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RC_1LG0LA_0LF1LD_0RF0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA1LC_1RG0RA_0RF1RD_0LF0LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_19 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD1RB_1LA---_0LD0LF_0LG1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD1LB_1RA---_0RD0RF_0RG1RF_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_20 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RA_1LE1LD_1LF0LA_---0RC_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0RD1LA_1RE1RD_1RF0RA_---0LC_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_21 : ~halts (TM_from_str "1RB1LE_1LC0LF_0RD1LB_0RE0RA_1RD0RC_0LE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_0LD1RB_0LE0LA_1LD0LC_0RE0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6116_22 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RA1LD_0RD0LC_1LG1RF_---0RE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LA1RD_0LD0RC_1RG1LF_---0LE_1RA0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_23 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE1LD_0RE1LA_1LF0RC_1LB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LE1RD_0LE1RA_1RF0LC_1RB0RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6116_24 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RC_0LA1RE_0LF0RC_0LG0LD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LC_0RA1LE_0RF0LC_0RG0RD_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
