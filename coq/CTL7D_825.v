(* CTL7D_825.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 825) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_00 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD1RA_0RE0LG_1LF---_0RG0LA_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD1LA_0LE0RG_1RF---_0LG0RA_0RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_01 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD1RA_0RE0LG_1LF---_1LF0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD1LA_0LE0RG_1RF---_1RF0RA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_02 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD1RA_0RE0LG_1LF---_1LF0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD1LA_0LE0RG_1RF---_1RF0RA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_03 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD1RA_1RE0LG_0LB---_1LF0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD1LA_1LE0RG_0RB---_1RF0RA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_825_04 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD1RE_1RE0LF_1LE0LD_1RG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD1LE_1LE0RF_1RE0RD_1LG0RA_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_05 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD---_1LE0LE_1RB0LD_1RB1RG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD---_1RE0RE_1LB0RD_1LB1LG_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_06 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD0RC_0LE---_1LA0LC_1LF0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD0LC_0RE---_1RA0RC_1RF0RG_1LA1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_07 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD0RG_0LD0LE_1LF0LA_1RA1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD0LG_0RD0RE_1RF0RA_1LA1LE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_08 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LE_1LF0LG_1LE0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RE_1RF0RG_1RE0RA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_09 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LE_1LF1LG_1LF0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RE_1RF1RG_1RF0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_10 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LE_1LF1RG_1LF0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RE_1RF1LG_1RF0RA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_11 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LG_1LF---_1LE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RG_1RF---_1RE0RA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_12 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LG_1LF---_1LF0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RG_1RF---_1RF0RA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_13 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RE_1LE---_1LF0RA_0LF1LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LE_1RE---_1RF0LA_0RF1RG_1LC0RA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_14 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD1RA_0RE0LF_0RF---_1LE0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD1LA_0LE0RF_0LF---_1RE0RG_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_15 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD1RA_1RE0LE_0LF---_1LG0RF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD1LA_1LE0RE_0RF---_1RG0LF_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_16 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD1RA_1RE0LE_0LF---_1LG0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD1LA_1LE0RE_0RF---_1RG0LG_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_17 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD1RA_1RE0LF_0LF---_0LG0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD1LA_1LE0RF_0RF---_0RG0LG_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_18 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD1RA_1RE0LF_1LF---_0LG1LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD1LA_1LE0RF_1RF---_0RG1RG_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_19 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LC0LD_1LE---_0LF0RC_1LG0LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1RC0RD_1RE---_0RF0LC_1RG0RE_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_20 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD---_1LE0RA_0RD0LF_0LE1LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD---_1RE0LA_0LD0RF_0RE1RA_1LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_21 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD1RA_0RE---_0LG0RF_0RD0LE_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD1LA_0LE---_0RG0LF_0LD0RE_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_22 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD1RC_1RE1LF_1RB0LD_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD1LC_1LE1RF_1LB0RD_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_23 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD1RC_1RE1LF_1RB1LF_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD1LC_1LE1RF_1LB1RF_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_825_24 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD0LG_1RE0RE_1LF1RE_---0LA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD0RG_1LE0LE_1RF1LE_---0RA_0RC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
