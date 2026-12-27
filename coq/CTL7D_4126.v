(* CTL7D_4126.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4126) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_00 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD---_0RE1LD_1LF1RB_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD---_0LE1RD_1RF1LB_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_01 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD1LA_1LE0RE_1LF---_1LG0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD1RA_1RE0LE_1RF---_1RG0RC_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4126_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD1RA_0RE1LA_1LF---_1LG0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD1LA_0LE1RA_1RF---_1RG0RC_1RA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_03 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0RA_1LE---_0LA0RF_1LF1LD_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD0LA_1RE---_0RA0LF_1RF1RD_1RE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_04 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_1LE0RG_1LF1RC_0LA---_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_1RE0LG_1RF1LC_0RA---_1LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_05 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD1RB_1RE---_1RF1RE_1LG0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD1LB_1LE---_1LF1LE_1RG0LA_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_06 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LB_1RE0RC_1RB1LA_0LG1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RB_1LE0LC_1LB1RA_0RG1RB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_07 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RF0LD_1LE0LE_1RB0LA_1RB0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LF0RD_1RE0RE_1LB0RA_1LB0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE1LA_0RB1LA_0RF---_0LA1LF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE1RA_0LB1RA_0LF---_0RA1RF_1RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RB1LB_1RB1RE_1LF0RB_0LA0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LB1RB_1LB1LE_1RF0LB_0RA0RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE0LD_0LC1RG_0RF0LA_0RD---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LE0RD_0RC1LG_0LF0RA_0LD---_1RE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA0LF_1RF1LE_0LC1RB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RA0RF_1LF1RE_0RC1LB_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_0LC---_1LA1RE_1RF0RE_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE1RD_0RC---_1RA1LE_1LF0LE_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_13 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LC_1RD0RE_1LF1RE_0RF1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RC_1LD0LE_1RF1LE_0LF1RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_14 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RD1LA_1LA0RE_1RF1LE_---0RA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1LD1RA_1RA0LE_1LF1RE_---0LA_1LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_15 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RD0LD_1LE0RB_1RF0RA_1RG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1LD0RD_1RE0LB_1LF0LA_1LG1LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_16 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RF1RD_0LD1RE_0RB1RC_---1RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LF1LD_0RD1LE_0LB1LC_---1LG_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_17 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA0LB_1RF0RF_0RA0LC_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---0RD_1RA0RB_1LF0LF_0LA0RC_1LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_18 : ~halts (TM_from_str "1RB0LG_1LC1RF_---0LD_0LE0LE_1LA0LA_0RA0RE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---0RD_0RE0RE_1RA0RA_0LA0LE_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_19 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_0RE1RB_1RE0RB_1LA0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_0LE1LB_1LE0LB_1RA0LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_20 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RD_1RE0RF_0LF1RG_0LA1LF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LD_1LE0LF_0RF1LG_0RA1RF_1LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_21 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RF_1LE1LD_1LB1LF_1RA0LA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LF_1RE1RD_1RB1RF_1LA0RA_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4126_22 : ~halts (TM_from_str "1RB0LG_1RC0LA_0LD0RE_---1LE_1RF0LF_1RC1LB_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0RD0LE_---1RE_1LF0RF_1LC1RB_1RB1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_23 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LC1RD_1LE1RA_1LG1LF_---0LA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RC1LD_1RE1LA_1RG1RF_---0RA_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4126_24 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RG_0RE---_1LF0RF_0LA0LD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LG_0LE---_1RF0LF_0RA0RD_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
