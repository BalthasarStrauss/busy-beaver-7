(* CTL7D_2656.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2656) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RE_1RF1LE_0RF1LC_---0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0LE_1LF1RE_0LF1RC_---0LG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2656_01 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0LF_0RE1RB_1RF---_1LB1LA_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD0RF_0LE1LB_1LF---_1RB1RA_1RA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2656_02 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD0RF_1RE0RE_1LA1RG_0LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD0LF_1LE0LE_1RA1LG_0RA0RF_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_03 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD1RA_---1LE_1LA0LB_0LD0LG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD1LA_---1RE_1RA0RB_0RD0RG_0LB1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_04 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1RA_1LA0RB_1LC0LG_---1LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1LA_1RA0LB_1RC0RG_---1RE_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_05 : ~halts (TM_from_str "1RB1LG_0LC0LG_0RG1RD_0RE---_1RF1RC_1LA0LE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RG_0LG1LD_0LE---_1LF1LC_1RA0RE_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_06 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD0RA_1RE0LF_1LB0RB_1LE0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD0LA_1LE0RF_1RB0LB_1RE0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_07 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RF_0LE0RC_1LC1LD_1LE1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LF_0RE0LC_1RC1RD_1RE1LD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_08 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD1LC_0LE0LA_1LA1RC_1LE---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD1RC_0RE0RA_1RA1LC_1RE---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_09 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD---_1RE1RD_1RF0LG_0LG0RA_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD---_1LE1LD_1LF0RG_0RG0LA_0RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_10 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LA_1LE0RB_1LA---_0LE1LB_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RA_1RE0LB_1RA---_0RE1RB_0LC0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_11 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD0LE_1RE0RD_0LB0LC_1RF1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD0RE_1LE0LD_0RB0RC_1LF1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_12 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD0RD_1RE0RC_0LB0LE_1RF1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD0LD_1LE0LC_0RB0RE_1LF1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2656_13 : ~halts (TM_from_str "1RB1LG_0RC1RA_0RD1LA_1LE0RE_0RF0RC_---1LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LA_0LD1RA_1RE0LE_0LF0LC_---1RD_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_14 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RA_0RE0LD_1LD1LF_0LA---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LA_0LE0RD_1RD1RF_0RA---_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_15 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA---_0RE1RB_1RF0RG_1LA1LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA---_0LE1LB_1LF0LG_1RA1RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_16 : ~halts (TM_from_str "1RB1LG_0RC1RF_0RD1RB_0LE---_1RF0LG_1LA0LC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0LD1LB_0RE---_1LF0RG_1RA0RC_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_17 : ~halts (TM_from_str "1RB1LG_1LC---_0RE0LD_0RC0LA_1RG1RF_1RC0RB_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0LE0RD_0LC0RA_1LG1LF_1LC0LB_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_18 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE1LD_1LB1LF_1RA0LA_0RB0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE1RD_1RB1RF_1LA0RA_0LB0LE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_19 : ~halts (TM_from_str "1RB1LG_1LC0RA_---0LD_1RE0LE_1RF1LB_1LA0LG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_---0RD_1LE0RE_1LF1RB_1RA0RG_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_20 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LD1RD_1RB1LE_0LF1LD_1RD0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RD1LD_1LB1RE_0RF1RD_1LD0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_21 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_1LE0RG_1LA1LA_---1RD_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LD0RC_1RE0LG_1RA1RA_---1LD_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_22 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LB_0RF0RE_1RA1RD_0LA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1LD1RB_0LF0LE_1LA1LD_0RA0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_23 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LA0RD_1LE1RD_0LC1LF_1RE1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0RA0LD_1RE1LD_0RC1RF_1LE1RA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2656_24 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LA1LA_0RF1LE_---0LC_---1RB_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RA1RA_0LF1RE_---0RC_---1LB_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
