(* CTL7D_2056.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2056) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA0LG_1RG1LF_1RG0LB_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA0RG_1LG1RF_1LG0RB_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC1LD_1RB0LD_0RB1RA_1RA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC1RD_1LB0RD_0LB1LA_1LA1RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LB---_1RB1RF_1LA0LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RB---_1LB1LF_1RA0RG_0RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD1LB_1RE---_0LC0RA_1LF1LE_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD1RB_1LE---_0RC0LA_1RF1RE_0LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_04 : ~halts (TM_from_str "1RB0LF_1LC1LA_---1LD_1RD0RE_1LF1RE_0LG1LB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_---1RD_1LD0LE_1RF1LE_0RG1RB_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_05 : ~halts (TM_from_str "1RB0LF_1LC1LA_0LD0LC_1RD0RE_1LF1RE_1LG1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_0RD0RC_1LD0LE_1RF1LE_1RG1RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_06 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LE1RD_1LB0RE_0RC0LA_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1RE1LD_1RB0LE_0LC0RA_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_07 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RG0RD_1LF1RE_1LA1RC_0RB1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_1LG0LD_1RF1LE_1RA1LC_0LB1RA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_08 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_0RE0RE_1LB1RE_0LG0LC_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_0LE0LE_1RB1LE_0RG0RC_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_09 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LG0LD_1RE0RB_1RA0LD_---0RG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0RG0RD_1LE0LB_1LA0RD_---0LG_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1RD0LB_1RF0LF_1LG0RA_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_1LD0RB_1LF0RF_1RG0LA_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB1RD_---0RB_1LF0RC_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LB1LD_---0LB_1RF0LC_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LC0RD_1LA1LD_1RG0RC_1RE1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RC0LD_1RA1RD_1LG0LC_1LE1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_13 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RB_1LE1RG_0LF---_1LB0RE_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LB_1RE1LG_0RF---_1RB0LE_0RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_14 : ~halts (TM_from_str "1RB0LF_1RC0LB_1LD1RC_---1LE_1RF1LA_0LD0RG_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1RD1LC_---1RE_1LF1RA_0RD0LG_0RE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_15 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD0RG_1RG1LE_0RA0LB_0LD---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD0LG_1LG1RE_0LA0RB_0RD---_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RE_1LA1LE_0LG0RC_1RE0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LE_1RA1RE_0RG0LC_1LE0RC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2056_17 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0LB_0LE0RB_---1LA_0LC0LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0RB_0RE0LB_---1RA_0RC0RG_0RC0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_18 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RE_1LE0LA_1RA0LA_0LG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LE_1RE0RA_1LA0RA_0RG1LD_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_19 : ~halts (TM_from_str "1RB0LF_1RC0RC_0LD1RB_1RG1LE_---0LA_1LD1LA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0RD1LB_1LG1RE_---0RA_1RD1RA_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_20 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD---_0LB1RE_1RB1LF_1LG1LA_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD---_0RB1LE_1LB1RF_1RG1RA_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_21 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD0LC_1LE1RA_---1LA_1LG0LG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD0RC_1RE1LA_---1RA_1RG0RG_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_22 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD0RE_1LE---_0LA1RA_1LG1LA_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD0LE_1RE---_0RA1LA_1RG1RA_0LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_23 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD1RG_1RE1RB_1LF1RB_0LA0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1LD1LG_1LE1LB_1RF1LB_0RA0RB_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2056_24 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1LB_0LE---_1LA1RE_1LE1LF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1RB_0RE---_1RA1LE_1RE1RF_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
