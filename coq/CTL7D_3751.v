(* CTL7D_3751.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3751) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_00 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RE_1LG0RB_1RF1LB_1LA0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0LE_1RG0LB_1LF1RB_1RA0LC_---1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_01 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD0RE_1LA1LC_0RB0LE_---0LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1RD0LE_1RA1RC_0LB0RE_---0RG_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_02 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LC0RD_1LE---_1LF0LF_0LG0LE_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0RC0LD_1RE---_1RF0RF_0RG0RE_1LG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_03 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD0RA_1LE0LE_0LF0LD_1RF1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD0LA_1RE0RE_0RF0RD_1LF1RG_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_04 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RA_1RE0LD_1LA1RF_1LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LA_1LE0RD_1RA1LF_1RG---_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_05 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD0LD_1LE0LA_0LF---_0LA1LF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD0RD_1RE0RA_0RF---_0RA1RF_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA1RG_0LD0LE_1LF1RC_1RC0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_0RA1LG_0RD0RE_1RF1LC_1LC0LB_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA0RE_---1LE_1RC1RF_1RA0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA0LE_---1RE_1LC1LF_1LA0RG_0RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB---_1RE0LB_1RF1RE_1RA0RG_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RB---_1LE0RB_1LF1LE_1LA0LG_1LD1LG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LE_---0RD_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RE_---0LD_1RB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3751_10 : ~halts (TM_from_str "1RB1LB_0LC0LA_0RF1LD_1RE1LA_---1RF_1RG0RC_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0LF1RD_1LE1RA_---1LF_1LG0LC_0RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3751_11 : ~halts (TM_from_str "1RB1LB_0LC0LA_0RF1LD_1RE1LA_---1RF_1RG1RF_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0LF1RD_1LE1RA_---1LF_1LG1LF_0RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_12 : ~halts (TM_from_str "1RB1LB_0LC0LA_1LG1LD_1RE1LA_---1RF_1RG1RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1RG1RD_1LE1RA_---1LF_1LG1LF_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_13 : ~halts (TM_from_str "1RB1LB_0LC0LG_1RD1LC_1RA0LE_---1LF_0LD1LG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RG_1LD1RC_1LA0RE_---1RF_0RD1RG_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_14 : ~halts (TM_from_str "1RB1LB_0RC0LF_0LC1RD_0RE0RF_1LF1RG_1LB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_0RC1LD_0LE0LF_1RF1LG_1RB0RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_15 : ~halts (TM_from_str "1RB1LB_0RC0LG_0LD1RD_1RE0RG_1LF0RF_---1LB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RG_0RD1LD_1LE0LG_1RF0LF_---1RB_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_16 : ~halts (TM_from_str "1RB1LB_0RC0RE_1RD0LD_1RE1LG_1LF0LA_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1LD0RD_1LE1RG_1RF0RA_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_17 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD1LE_1RE0RD_0LB0LE_1LG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD1RE_1LE0LD_0RB0RE_1RG1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_18 : ~halts (TM_from_str "1RB1LB_1LC---_0RD0LD_1LE0RF_1LF1LC_1RG0LA_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0LD0RD_1RE0LF_1RF1RC_1LG0RA_1RA1LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_19 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0LB_1RF1RE_0RF0RG_1RB1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LD0RB_1LF1LE_0LF0LG_1LB1LC_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_20 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RD1LD_0LE0RA_1RF1LD_0RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1LD1RD_0RE0LA_1LF1RD_0LG0LB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_21 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD1RA_0LE1LD_1RF0LF_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RD1LA_0RE1RD_1LF0RF_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_22 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RD0LB_1LF1RA_0LA1RD_1LG0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1LD0RB_1RF1LA_0RA1LD_1RG0RF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_23 : ~halts (TM_from_str "1RB1LB_1LC1LD_---1RD_1RG1LE_1RG0LF_1LA0LD_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_---1LD_1LG1RE_1LG0RF_1RA0RD_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3751_24 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RF0LD_1LA0LA_1LG0RA_1RC0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1LF0RD_1RA0RA_1RG0LA_1LC0LE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
