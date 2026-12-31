(* CTL7D_7044.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7044) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_00 : ~halts (TM_from_str "1RB1LD_1LB0LC_1RD1RE_1LC0RB_0RF1RA_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0RC_1LD1LE_1RC0LB_0LF1LA_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7044_01 : ~halts (TM_from_str "1RB1LD_1LB0RC_1LC1LA_0LE0LA_1RF0RA_0RG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0LC_1RC1RA_0RE0RA_1LF0LA_0LG1LF_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_02 : ~halts (TM_from_str "1RB1LD_1LC0LF_0RD0LB_0LA0RE_1RD0RA_0LC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_0LD0RB_0RA0LE_1LD0LA_0RC0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_03 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RD0LD_1RE0LA_1RF0RG_0RB0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0LD0RD_1LE0RA_1LF0LG_0LB0LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_04 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RF_0LE0LD_0RA1RG_0RF0RD_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LF_0RE0RD_0LA1LG_0LF0LD_1LG0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_05 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RC_1RG1LE_1LA0RF_1LF1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD1LC_1LG1RE_1RA0LF_1RF1LE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_06 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1LF_0LE0RE_1LB0LG_0LA0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD1RF_0RE0LE_1RB0RG_0RA0LF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_07 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0LG_0LE0RE_1LA0LF_1RG---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0RG_0RE0LE_1RA0RF_1LG---_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_08 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1RE_0LG1LC_0LG1RF_---0RA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1LE_0RG1RC_0RG1LF_---0LA_1RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_09 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LA0RB_0LF1LE_1LC0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LG_1RA0LB_0RF1RE_1RC0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7044_10 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0LG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0RG_1RE1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_11 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RE_1RE---_0LA0RF_0LG0RG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LE_1LE---_0RA0LF_0RG0LG_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7044_12 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RE1RD_1RF0RC_0RD---_0LG1LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1LE1LD_1LF0LC_0LD---_0RG1RB_0LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_13 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0LD_1RE0RB_0LA0RB_1LG1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0RD_1LE0LB_0RA0LB_1RG1RD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1LE_0LE0RB_1LF1RE_0RD0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1RE_0RE0LB_1RF1LE_0LD0RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_15 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0RE_1LE0LG_---1LF_1RA1LB_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD0LE_1RE0RG_---1RF_1LA1RB_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_16 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_1LE1LB_0RD1LD_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_1RE1RB_0LD1RD_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_17 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RD_1LE1LF_0RA0LC_---1LG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LD_1RE1RF_0LA0RC_---1RG_0RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LB1LD_1RA1RB_---0RF_0RC0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RB1RD_1LA1LB_---0LF_0LC0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7044_19 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0LA_1RF0LE_1RG0LD_0RC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0RA_1LF0RE_1LG0RD_0LC1LA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_20 : ~halts (TM_from_str "1RB1RB_1LC0LE_1RD0LB_1RE1RC_0RF0RG_0LB---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_1LD0RB_1LE1LC_0LF0LG_0RB---_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7044_21 : ~halts (TM_from_str "1RB1RB_1LC1RA_1LD0LC_1RD0LE_---0LF_1RF0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LA_1RD0RC_1LD0RE_---0RF_1LF0LG_0LA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_22 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LA1LD_1LE0LC_1RC1LC_1RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RA1RD_1RE0RC_1LC1RC_1LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_23 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LF0LD_1LE1RE_0RA0LB_1RA1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RF0RD_1RE1LE_0LA0RB_1LA1RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7044_24 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LC0RD_---0RE_0RF0LG_1LF1LA_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RC0LD_---0LE_0LF0RG_1RF1RA_0RE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
