(* CTL7D_503.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 503) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_00 : ~halts (TM_from_str "1RB0LG_1RC0LA_0LC1RD_0RE---_1RF1LE_1LG1RB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0RC1LD_0LE---_1LF1RE_1RG1LB_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_01 : ~halts (TM_from_str "1RB0LG_1RC0LA_0LD0RB_0LF1RE_1LD0RE_1LB1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0RD0LB_0RF1LE_1RD0LE_1RB1RF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_02 : ~halts (TM_from_str "1RB0LG_1RC0LA_0LD0RB_1RE1LD_1LF0RE_0LA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0RD0LB_1LE1RD_1RF0LE_0RA0RF_---1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_03 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RB_0LF1RE_1LD0RE_1LB1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD0LB_0RF1LE_1RD0LE_1RB1RF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_04 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RE_0LA1LD_0RF0LE_0LA1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD0LE_0RA1RD_0LF0RE_0RA1RB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_05 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RF_1RE1LD_0LA1LB_0RE0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD0LF_1LE1RD_0RA1RB_0LE0RF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_06 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RA_0LF0LE_---0LD_1RF0RC_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LA_0RF0RE_---0RD_1LF0LC_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_07 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD0RB_1LE0RF_1LF0LE_0LA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD0LB_1RE0LF_1RF0RE_0RA1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_08 : ~halts (TM_from_str "1RB0LG_1RC0LB_0RD1RC_0RE1RG_1RF0LF_1RG---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_0LD1LC_0LE1LG_1LF0RF_1LG---_1RA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_09 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD1RF_1LB0RE_---1LC_0RD1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1RD1LF_1RB0LE_---1RC_0LD1LG_0LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_10 : ~halts (TM_from_str "1RB0LG_1RC0LB_1RD1RE_1RE0RE_1LF0RA_---1LA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1LD1LE_1LE0LE_1RF0LA_---1RA_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_11 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1RF_0LA1LE_1LA1LD_0RG0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1LF_0RA1RE_1RA1RD_0LG0LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_12 : ~halts (TM_from_str "1RB0LG_1RC0LC_1RD1LB_1RE1LA_1RF0RB_1LF1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_1LD1RB_1LE1RA_1LF0LB_1RF1RD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_503_13 : ~halts (TM_from_str "1RB0LG_1RC0LD_0RD1RB_1LE1RF_1LB1LG_0RE---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_0LD1LB_1RE1LF_1RB1RG_0LE---_0LB1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_14 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RF_0LA0LE_0RB0LB_1RA---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD0LF_0RA0RE_0LB0RB_1LA---_1LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_15 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RG_1RE0LE_1RA0RF_1LC1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD0LG_1LE0RE_1LA0LF_1RC1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_16 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD0RA_1LE1LB_---1LF_1LA1LF_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1LD0LA_1RE1RB_---1RF_1RA1RF_1RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_17 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD0RA_1LE1LB_---1RF_1LA1LF_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1LD0LA_1RE1RB_---1LF_1RA1RF_1RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_18 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD0RA_1RE1LB_0LF---_1LA1LF_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1LD0LA_1LE1RB_0RF---_1RA1RF_1RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_503_19 : ~halts (TM_from_str "1RB0LG_1RC0LE_0RD0RF_1LD1LB_0LA1LE_0RD0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_0LD0LF_1RD1RB_0RA1RE_0LD0RB_---1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_20 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RB_1LB1LF_1LA1LB_1LD0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD0LB_1RB1RF_1RA1RB_1RD0RF_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_21 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RC_1LE1LF_0RB0LB_---0RA_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD0LC_1RE1RF_0LB0RB_---0LA_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_22 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RF_0RE---_1LB0LC_1LG0RA_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD1LF_0LE---_1RB0RC_1RG0LA_1RB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_23 : ~halts (TM_from_str "1RB0LG_1RC0LF_0RD1RA_1LE0RA_1RB---_1LB1LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0LD1LA_1RE0LA_1LB---_1RB1RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_503_24 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RB_0LA1LE_1RA1LD_0RE0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD0LB_0RA1RE_1LA1RD_0LE0RF_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
