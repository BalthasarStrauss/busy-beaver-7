(* CTL7D_5827.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5827) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_00 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RA_---0LE_1LG1LF_0RD1RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LA_---0RE_1RG1RF_0LD1LB_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_01 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LA0RB_---1LE_1LF1LG_1RG1RC_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1RA0LB_---1RE_1RF1RG_1LG1LC_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_02 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD0RF_0LD0LE_1LA1RG_1RC1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD0LF_0RD0RE_1RA1LG_1LC1LE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_03 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC0LA_1LE1RC_1LF1LG_1RB0RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC0RA_1RE1LC_1RF1RG_1LB0LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_04 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RA0LB_1LF0RE_0LC0LD_---1LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LA0RB_1RF0LE_0RC0RD_---1RG_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_05 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LF0RA_1RE1LB_1RC---_0RE1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RF0LA_1LE1RB_1LC---_0LE1RG_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_06 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LB1LA_---1RE_0RF0LG_0RB0RE_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RB1RA_---1LE_0LF0RG_0LB0LE_1RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_07 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RC_1LF1LC_0LA0RB_1LB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA0LC_1RF1RC_0RA0LB_1RB1RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_08 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1RF_0LA0LC_0RF0RE_0RB1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA1LF_0RA0RC_0LF0LE_0LB1LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RG_0LA0LE_1LF0RE_0RB0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LG_0RA0RE_1RF0LE_0LB0RA_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_10 : ~halts (TM_from_str "1RB0LD_1RC0RC_1RD0RC_0LE0RA_1LG0RF_1LD---_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1LD0LC_0RE0LA_1RG0LF_1RD---_1RB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_0LD1RA_1LF0RB_1LE0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LG_0RD1LA_1RF0LB_1RE0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD0RG_1LA0LD_0RF---_0LB0RA_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD0LG_1RA0RD_0LF---_0RB0LA_0RE1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD1RG_1LA0LD_0RF---_0LB0RA_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD1LG_1RA0RD_0LF---_0RB0LA_1LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RB_0LD1RE_0LE1RA_1LF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LB_0RD1LE_0RE1LA_1RF0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_15 : ~halts (TM_from_str "1RB0LD_1RC1LD_0LA---_0RD1LE_0RF1LA_0RG1RF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RD_0RA---_0LD1RE_0LF1RA_0LG1LF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_16 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0LG_0RA1LE_1LF1LD_1RB1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0RG_0LA1RE_1RF1RD_1LB1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_17 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1RD_1LA0RB_1RC1LC_1LF0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1LA1LD_1RA0LB_1LC1RC_1RF0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_18 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1RD_1LA0RB_1RE1LC_1LF0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1LA1LD_1RA0LB_1LE1RC_1RF0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_19 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LF_0LA1RF_1LF1LD_0RG0LE_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0RF_0RA1LF_1RF1RD_0LG0RE_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_20 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_0LA0RB_1LF1LD_0RD0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_0RA0LB_1RF1RD_0LD0RE_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_21 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RC_0LA1LF_1LB0RB_1RA0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1LC_0RA1RF_1RB0LB_1LA0RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_22 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1LA_1LA1LG_1LF---_0LC0LC_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD1RA_1RA1RG_1RF---_0RC0RC_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5827_23 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RD_0LA1RA_1LF0LB_1LG0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0LD_0RA1LA_1RF0RB_1RG0RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5827_24 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RA_1LA1LC_1RC0LF_1LE0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LA_1RA1RC_1LC0RF_1RE0RF_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
