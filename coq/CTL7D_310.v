(* CTL7D_310.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 310) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_00 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD1RG_1LE0RA_0RB1LE_1LC1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD1LG_1RE0LA_0LB1RE_1RC1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_01 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD1LE_1RE0LF_1LF0RA_0LA1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD1RE_1LE0RF_1RF0LA_0RA1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_02 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RF_1LA0LE_1RF0LF_0RC0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LF_1RA0RE_1LF0RF_0LC0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_03 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1LC_1LE0LA_1RF---_0LC0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1RC_1RE0RA_1LF---_0RC0LG_1LF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_04 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0LC_1RE0LC_1RG0RF_1RE---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0RC_1LE0RC_1LG0LF_1LE---_1LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_05 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RF_1RA0LE_1RB0LD_1RA1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LF_1LA0RE_1LB0RD_1LA1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_06 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LD0RE_1LB1LC_0RF1RC_---1RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_0RD0LE_1RB1RC_0LF1LC_---1LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_07 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA---_1LB1RF_1RG0LA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA---_1RB1LF_1LG0RA_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_08 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RA0LE_0RC0LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LA0RE_0LC0RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_09 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LA1RA_1LE0LG_0LF1LD_1RB---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0RA1LA_1RE0RG_0RF1RD_1LB---_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_10 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD0LB_0LE1LD_0RF0RG_1RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_0RD0RB_0RE1RD_0LF0LG_1LG---_0LA1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_11 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD0LA_1RE1LG_0RF0RG_1LC1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0LD0RA_1LE1RG_0LF0LG_1RC1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_12 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RF_1RA0LE_0RC0LD_1RA1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD0LF_1LA0RE_0LC0RD_1LA1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_13 : ~halts (TM_from_str "1RB0LB_1RC1RG_1RD1RA_1LE1LE_1LF0LD_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1LD1LA_1RE1RE_1RF0RD_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_14 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LE_0RE0LC_1LC0LF_1RG---_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA0RE_0LE0RC_1RC0RF_1LG---_0LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_310_15 : ~halts (TM_from_str "1RB0LC_0LA0RG_0RD1LF_0RE1RD_1RA0RF_1LC0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LG_0LD1RF_0LE1LD_1LA0LF_1RC0RF_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_16 : ~halts (TM_from_str "1RB0LC_0LA0RG_1LD0LB_1RE1LD_1RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LG_1RD0RB_1LE1RD_1LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_17 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LD_1LA0LE_1LG1RF_0RB1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RD_1RA0RE_1RG1LF_0LB1RD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_18 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RA1LD_0LE1LG_1LA1LF_0RG1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LA_1LA1RD_0RE1RG_1RA1RF_0LG1RD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_19 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LD0LD_1RE1LF_1RA1RE_0LE1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1RD0RD_1LE1RF_1LA1LE_0RE1RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_20 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LD1LD_0LE---_1LF0RC_1LA1RA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1RD1RD_0RE---_1RF0LC_1RA1LA_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_21 : ~halts (TM_from_str "1RB0LC_0LC1LF_0LE0RD_1LB0RB_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RF_0RE0LD_1RB0LB_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_22 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LD1LC_0RA1LG_0RF1RE_1RB0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_0RD1RC_0LA1RG_0LF1LE_1LB0RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_23 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_1LE1LF_0RD0LB_0LA0RG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_1RE1RF_0LD0RB_0RA0LG_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_24 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RC_1RA0LE_0LF0LD_0RG1RB_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD1LC_1LA0RE_0RF0RD_0LG1LB_1RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
