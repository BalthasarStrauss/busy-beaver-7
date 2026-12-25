(* CTL7D_902.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 902) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_00 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0LE_0LB0LA_0RG1RF_1RE---_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD0RE_0RB0RA_0LG1LF_1LE---_0RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_01 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_1RB1LC_1RF0RB_0RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_1LB1RC_1LF0LB_0LA0LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_902_02 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LA0LD_1RE1LF_1RA1LG_1RA0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LA_1RA0RD_1LE1RF_1LA1RG_1LA0RE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_03 : ~halts (TM_from_str "1RB0LC_0LC1RD_1RE1LA_1LC0RF_1RF0RA_1RE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1LE1RA_1RC0LF_1LF0LA_1LE0RG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_04 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_1LE0RE_0LA0LB_0LA0RG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_1RE0LE_0RA0RB_0RA0LG_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_05 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RB_1LE1LC_0LA1LF_1LG---_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LB_1RE1RC_0RA1RF_1RG---_1RC1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_06 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1RE1RA_1LF0RD_0LC1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_0LD0LG_1LE1LA_1RF0LD_0RC1RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_07 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LF_1LA1RD_1RE0RD_1LD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0RF_1RA1LD_1LE0LD_1RD1RG_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_08 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LG_1LA0RG_0RF1LE_---1RA_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RG_1RA0LG_0LF1RE_---1LA_0RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_09 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LF_1RE1LD_1LF0RD_0RC1LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RF_1LE1RD_1RF0LD_0LC1RG_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_10 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RE_1LE1LG_1RC0RF_1RC1RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD1LE_1RE1RG_1LC0LF_1LC1LG_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LG_0RE0RA_1LF1RD_1LG0LA_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RG_0LE0LA_1RF1LD_1RG0RA_0LF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_12 : ~halts (TM_from_str "1RB0LC_1LA0LC_1RD0LA_0RE0RG_1RF1RD_1LC---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RC_1LD0RA_0LE0LG_1LF1LD_1RC---_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_902_13 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD0LG_1LE0RE_1LB0LF_1RF1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RE_1RD0RG_1RE0LE_1RB0RF_1LF1LD_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_1LB0LB_1RG1LF_1LD1RD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_1RB0RB_1LG1RF_1RD1LD_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_15 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LF_1RE1RG_1RB1RD_1LE1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD0RF_1LE1LG_1LB1LD_1RE1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_16 : ~halts (TM_from_str "1RB0LC_1LA1LF_0RD0LA_0RE1RA_1RF0LB_1LB1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_0LD0RA_0LE1LA_1LF0RB_1RB1LG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_17 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RG_---1RF_1RA1RB_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LG_---1LF_1LA1LB_0LE1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_18 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD1RG_0RE0LB_1LG1RF_0RA1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RD1LG_0LE0RB_1RG1LF_0LA1LC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_19 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LA_0RB1LA_1RF0RG_1LA0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RA_0LB1RA_1LF0LG_1RA0LD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_20 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB---_1LB0RF_1RG1RB_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB---_1RB0LF_1LG1LB_0RG1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_21 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD1LG_1RD0RE_1RA1LF_1LC---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1RD1RG_1LD0LE_1LA1RF_1RC---_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_22 : ~halts (TM_from_str "1RB0LC_1LB1RC_---1RD_1RE0LG_1LF0RF_1RA1LD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_---1LD_1LE0RG_1RF0LF_1LA1RD_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_23 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_0RF1LF_---1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_0LF1RF_---1RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_902_24 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LF1LD_1RE1LA_1LC1RE_1LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RF1RD_1LE1RA_1RC1LE_1RA1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
