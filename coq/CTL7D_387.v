(* CTL7D_387.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 387) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RD_1RA0LA_1RC1LE_1LC1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LD_1LA0RA_1LC1RE_1RC1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_01 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RG_1LA1RD_0LD1LE_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LG_1RA1LD_0RD1RE_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0LB_1LE0RA_0LG0LF_0LA0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD0RB_1RE0LA_0RG0RF_0RA0RB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RA_0RE---_1LA0LC_1LE0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD0LA_0LE---_1RA0RC_1RE0RG_0LB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_04 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RD_1LE1RC_0LG1LA_0RD1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD0LD_1RE1LC_0RG1RA_0LD1RB_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RG_1LA1RD_0LD1LE_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD0LG_1RA1LD_0RD1RE_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_06 : ~halts (TM_from_str "1RB0LE_1RC1LG_0LD0RE_0LE1LD_1RF1LB_1RC0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_0RD0LE_0RE1RD_1LF1RB_1LC0RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_07 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD---_1LC1LE_1LF0LF_1LA0RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD---_1RC1RE_1RF0RF_1RA0LD_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_08 : ~halts (TM_from_str "1RB0LE_1RC1LG_1RD1LB_1LA0RF_1LC0LA_1LC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1LD1RB_1RA0LF_1RC0RA_1RC1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_09 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1LF0RE_0LD1LC_1RG1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LF_1RF0LE_0RD1RC_1LG1RE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RE_0LF0LC_1LF0RB_1LG1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LE_0RF0RC_1RF0LB_1RG1RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_387_11 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RF_1LA1LB_0RA0LD_1RC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LF_1RA1RB_0LA0RD_1LC1LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1LC_1LA0RF_---0LC_0RG0LB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD1RC_1RA0LF_---0RC_0LG0RB_0RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1LE_1LE0RG_0LB1LF_1LA1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD1RE_1RE0LG_0RB1RF_1RA1RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_14 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0LF_1LD1RA_1RC0LA_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0RF_1RD1LA_1LC0RA_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_15 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0LA_0RD1RE_0LG0LF_---0RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0RA_0LD1LE_0RG0RF_---0LC_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_16 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0LB_0LE0LD_1RF0RC_1RE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0RB_0RE0RD_1LF0LC_1LE0LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_17 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_0LE0LA_1RA0LA_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_0RE0RA_1LA0RA_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_18 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_1LG0LA_1RA0LA_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_1RG0RA_1LA0RA_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_387_19 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD1RD_1LF1LE_1LD0RA_0LG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD1LD_1RF1RE_1RD0LA_0RG1RA_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_20 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RA_1LE0RG_1LF0LF_1RC0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD0LA_1RE0LG_1RF0RF_1LC0RA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_21 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RG_1LE0RA_1LA0LF_1LE1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD0LG_1RE0LA_1RA0RF_1RE1RE_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_22 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1LE_0LC0RG_0LF1LC_0RA---_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD1RE_0RC0LG_0RF1RC_0LA---_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_23 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0LF_1LE1LD_1RF0LC_0RA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD0RF_1RE1RD_1LF0RC_0LA0RG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_387_24 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0LG_1LE1LD_1RF0LC_0RA0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD0RG_1RE1RD_1LF0RC_0LA0LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
