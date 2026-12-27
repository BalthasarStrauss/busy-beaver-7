(* CTL7D_3262.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3262) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RA_1LA0LD_1LF0LG_0LA---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1LA_1RA0RD_1RF0RG_0RA---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_01 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0RF_1RA1LE_0LD0LE_1RC0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0LF_1LA1RE_0RD0RE_1LC0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA0RD_1LA0LA_1RB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RF_1RA0LD_1RA0RA_1LB1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RF_1LA1RG_1LA0LA_1RB0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LF_1RA1LG_1RA0RA_1LB0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3262_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1RE0RA_1LA0LE_1RC---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LG_1LE0LA_1RA0RE_1LC---_1LD0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LD_1LA0RE_1LA0LA_1RB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RD_1RA0LE_1RA0RA_1LB1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_0LA1LA_1RF0RF_0LD0LE_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD---_0RA1RA_1LF0LF_0RD0RE_0LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_07 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD1RF_1LE0RE_1LB0LB_1LD0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD1LF_1RE0LE_1RB0RB_1RD0LG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RC_1LE1RD_0LB1LF_1LG1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_0LD1LC_1RE1LD_0RB1RF_1RG1RA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_09 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_1LE0RF_1LA1LF_0RA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LG_1RE0LF_1RA1RF_0LA0LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_10 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_1LA0LA_0RD0LA_0RD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_1RA0RA_0LD0RA_0LD0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_11 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RG_1LA0LA_1RF0LA_1LB---_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LG_1RA0RA_1LF0RA_1RB---_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_12 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0LF_1LA1RB_1LA1LC_---0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0RF_1RA1LB_1RA1RC_---0RG_1RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LB_1LE1LE_1LA0LD_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RB_1RE1RE_1RA0RD_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LC_1LE---_1RB1LA_0LC1RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RC_1RE---_1LB1RA_0RC1LG_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3262_15 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RE_0LE---_1LA1LE_0RA1RG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LE_0RE---_1RA1RE_0LA1LG_0RC0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_16 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD1LC_1RE0LE_1RA1LG_---0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_0RD1RC_1LE0RE_1LA1RG_---0LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3262_17 : ~halts (TM_from_str "1RB0LF_0LC0LE_1RF1RD_1RE1RG_1LA0LC_0RC0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RE_1LF1LD_1LE1LG_1RA0RC_0LC0RB_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_18 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE1LG_1RA0RA_0LD1RF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RA_1LE1RG_1LA0LA_0RD1LF_0RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_19 : ~halts (TM_from_str "1RB0LF_0LC1LC_0RE1LD_1LC0LA_0RA1RE_0LG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_0LE1RD_1RC0RA_0LA1LE_0RG1LB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_20 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RA1RD_0RE---_1LE1RF_1RG0LA_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0LA1LD_0LE---_1RE1LF_1LG0RA_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_21 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD0LA_1LE1LB_1LF1LG_1LB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_0LD0RA_1RE1RB_1RF1RG_1RB1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_22 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_1LE---_1RA0LC_1RB0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_1RE---_1LA0RC_1LB0RG_1RF1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_23 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0RA_---1LF_0LG1LD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_1RE0LA_---1RF_0RG1RD_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3262_24 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RA_1RE0RF_0RA0LA_0RG1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD1LA_1LE0LF_0LA0RA_0LG1RC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
