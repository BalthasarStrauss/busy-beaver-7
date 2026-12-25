(* CTL7D_237.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 237) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_00 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD0LB_0LE0LD_1LF1LD_1RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD0RB_0RE0RD_1RF1RD_1LB1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_01 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD0RA_0LE0LD_1LF1LD_0LG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD0LA_0RE0RD_1RF1RD_0RG1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_02 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD0RA_0LE0LD_1LF1LD_0RF1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD0LA_0RE0RD_1RF1RD_0LF1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_03 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD0RA_0LE0LD_1LF1LD_1RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD0LA_0RE0RD_1RF1RD_1LB1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_04 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1LB_0RE0RB_1LE1LF_0RC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1RB_0LE0LB_1RE1RF_0LC1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_05 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1RC_0LE0LD_1LF1LD_0LG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1LC_0RE0RD_1RF1RD_0RG1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_06 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1RC_0LE0LD_1LF1LD_0RF1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1LC_0RE0RD_1RF1RD_0LF1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_07 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1RC_0LE0LD_1LF1LD_1RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1LC_0RE0RD_1RF1RD_1LB1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_08 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RA_0LA0LE_---1LF_0LG0RA_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LA_0RA0RE_---1RF_0RG0LA_0LD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_09 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RE_0LA1LD_1RF0LA_1RA1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LE_0RA1RD_1LF0RA_1LA1LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_10 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD0RF_0LE1LC_1RA1LE_1RE1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD0LF_0RE1RC_1LA1RE_1LE1RB_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_11 : ~halts (TM_from_str "1RB0LB_0LC---_1LE1LD_1LC0RG_1RF0LA_1RC0RG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_1RE1RD_1RC0LG_1LF0RA_1LC0LG_0LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_12 : ~halts (TM_from_str "1RB0LB_0LC---_1LE1LD_1LC0RG_1RF0LA_1RC0RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_1RE1RD_1RC0LG_1LF0RA_1LC0LG_0LE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_13 : ~halts (TM_from_str "1RB0LB_0LC---_1RE1LD_0LC0RA_0RF1LD_1RG1RE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_1LE1RD_0RC0LA_0LF1RD_1LG1LE_1RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_14 : ~halts (TM_from_str "1RB0LB_0LC0LA_0RD1LB_1RD1RE_0RF1LB_1RG1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_0LD1RB_1LD1LE_0LF1RB_1LG1RC_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_15 : ~halts (TM_from_str "1RB0LB_0LC0LA_0RD1LB_1RD1RE_0RF1LB_1RG1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_0LD1RB_1LD1LE_0LF1RB_1LG1RC_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_16 : ~halts (TM_from_str "1RB0LB_0LC0LA_0RD1LB_1RD1RE_0RF1LB_1RG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_0LD1RB_1LD1LE_0LF1RB_1LG1LE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_17 : ~halts (TM_from_str "1RB0LB_0LC0LA_0RD1LB_1RD1RE_0RF1LB_1RG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_0LD1RB_1LD1LE_0LF1RB_1LG1LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_18 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RE0RD_1RC0LF_1LB0RF_1RG0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LE0LD_1LC0RF_1RB0LF_1LG0LD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_19 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RE0RD_1RC0LG_1LB0RF_1RD0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LE0LD_1LC0RG_1RB0LF_1LD0LD_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_237_20 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RF0RD_1RE0LB_0RB1RE_1RG---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LF0LD_1LE0RB_0LB1LE_1LG---_1RA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_21 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RE1LA_1LG1LE_1RF0RC_1RA1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RD_0LE1RA_1RG1RE_1LF0LC_1LA1LC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_22 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RE1LA_1LG1LE_1RF0RC_1RA1RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RD_0LE1RA_1RG1RE_1LF0LC_1LA1LC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_23 : ~halts (TM_from_str "1RB0LB_0LC0LE_---0LD_1RA1LE_1RD1LF_1RG1LA_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RE_---0RD_1LA1RE_1LD1RF_1LG1RA_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_237_24 : ~halts (TM_from_str "1RB0LB_0LC0LF_0RE1LD_1LB1LC_0RD1RE_0RG0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RF_0LE1RD_1RB1RC_0LD1LE_0LG0RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
