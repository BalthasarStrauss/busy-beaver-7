(* CTL7D_3902.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3902) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_00 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RB_0LE0LB_0LG0LF_1RE---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LB_0RE0RB_0RG0RF_1LE---_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_01 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1RB_1LE0RG_---1LF_0LA0LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1LB_1RE0LG_---1RF_0RA0RG_1LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_02 : ~halts (TM_from_str "1RB0LC_0RC1LF_1RD0LD_0RE0LG_1LA0LB_0LC1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_1LD0RD_0LE0RG_1RA0RB_0RC1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_03 : ~halts (TM_from_str "1RB0LC_0RC1RA_1RD0LG_0RE1RF_1LC1RE_1RE---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1LD0RG_0LE1LF_1RC1LE_1LE---_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_04 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LE_1LE1RD_0LF1LA_1RB0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0RE_1RE1LD_0RF1RA_1LB0LG_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_05 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LF_1LA1LD_---0RF_1RG1LA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RF_1RA1RD_---0LF_1LG1RA_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_06 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1LC_1RE1LF_1LC0LB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD1RC_1LE1RF_1RC0RB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LE_1RA0RA_1LF---_0LG1RA_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1RE_1LA0LA_1RF---_0RG1LA_1RB1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LA_1RE---_0RF1RG_1LD1RE_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RA_1LE---_0LF1LG_1RD1LE_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RE_0RE0RG_1LB---_1RD0RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LE_0LE0LG_1RB---_1LD0LA_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_10 : ~halts (TM_from_str "1RB0LC_1LA1LA_1RD0LA_0RE1RG_1RF1RD_1LC---_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RA_1LD0RA_0LE1LG_1LF1LD_1RC---_0RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3902_11 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB1RE_1RA1LE_0RC0LF_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB1LE_1LA1RE_0LC0RF_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LA_0RE1LC_1RF1RG_0RA0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RD0RA_0LE1RC_1LF1LG_0LA0LB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB0LA_0RG1RE_0RF---_1RC0RB_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB0RA_0LG1LE_0LF---_1LC0LB_0RB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_1LC0LC_1RB0RF_1RG0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA1RD_1RC0RC_1LB0LF_1LG0RC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_15 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RF0LD_0LE1LA_1LA0RA_1RG---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LF0RD_0RE1RA_1RA0LA_1LG---_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3902_16 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE0LD_1LE0RB_1RF0LA_0RA0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE0RD_1RE0LB_1LF0RA_0LA0LF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_17 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD0LB_1RF1RE_1RD0RC_1LG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LD0RB_1LF1LE_1LD0LC_1RG---_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_18 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LD1LA_1LF1RE_0RF0LA_0LG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RD1RA_1RF1LE_0LF0RA_0RG0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3902_19 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA0LD_1RE1RG_0RF0RA_0LG1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA0RD_1LE1LG_0LF0LA_0RG1LD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_20 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LE0RD_---0LB_1RE0RA_0RB1RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RE0LD_---0RB_1LE0LA_0LB1LG_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_21 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LE1RD_0LF0RE_1LD1RD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0RE1LD_0RF0LE_1RD1LD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_22 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LG_1RE1LD_0RF1RE_1LC1RF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD1RG_1LE1RD_0LF1LE_1RC1LF_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_23 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LC_1RE1LE_1LD0RF_0RG0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RA_0LD1RC_1LE1RE_1RD0LF_0LG0RG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3902_24 : ~halts (TM_from_str "1RB0LC_1RC0LG_0RD0RF_1LE0RE_1LA0RB_0RE---_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_0LD0LF_1RE0LE_1RA0LB_0LE---_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
