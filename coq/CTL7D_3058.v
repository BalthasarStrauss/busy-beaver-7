(* CTL7D_3058.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3058) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3058_00 : ~halts (TM_from_str "1RB1RF_0LC1LA_0LD1LD_1LE1LC_1LA0RD_1RG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RA_0RD1RD_1RE1RC_1RA0LD_1LG0LA_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3058_01 : ~halts (TM_from_str "1RB1RF_0LC1LD_1RA0LD_1LB0RE_1RD0LF_0RG1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RD_1LA0RD_1RB0LE_1LD0RF_0LG1RE_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_02 : ~halts (TM_from_str "1RB1RF_0LC1LF_0LD1LB_1RE0LG_1RD1RA_1LB0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RF_0RD1RB_1LE0RG_1LD1LA_1RB0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_03 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LE1LF_1LF---_1LB0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_1RE1RF_1RF---_1RB0RG_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_04 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0RD_1LE0LG_0LE0LA_0LD---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD0LD_1RE0RG_0RE0RA_0RD---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_05 : ~halts (TM_from_str "1RB1RF_0RC1LB_0LD1LF_1RE0LG_0LC1LA_1RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_0RD1RF_1LE0RG_0RC1RA_1LA0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_06 : ~halts (TM_from_str "1RB1RF_1LC---_0RG1LD_1LE1LC_0RA0LC_1RG0RE_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LG1RD_1RE1RC_0LA0RC_1LG0LE_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_07 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RD1LE_---0LA_0RG1RB_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LD1RE_---0RA_0LG1LB_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3058_08 : ~halts (TM_from_str "1RB1RF_1LC0LB_---0LD_1RE0LF_1LF0RD_1LD0RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_---0RD_1LE0RF_1RF0LD_1RD0LG_1RE1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_09 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1LB_1RE0LC_0RA1RE_1RG0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1RB_1LE0RC_0LA1LE_1LG0LE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_10 : ~halts (TM_from_str "1RB1RF_1LC0LE_0RE1LD_1LB0LD_1LD1RA_1RG0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0LE1RD_1RB0RD_1RD1LA_1LG0LB_1RE---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_11 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RA0RC_1RG1LB_0RD---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RB_1LA0LC_1LG1RB_0LD---_1LE1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RA0RD_0LB0LE_1LD0RD_0RA1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LA0LD_0RB0RE_1RD0LD_0LA1LG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_13 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RB0LD_1LE0LC_1RF1RG_1RA0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1LB0RD_1RE0RC_1LF1LG_1LA0LE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_0RE1LD_1LF1LB_0RA1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_0LE1RD_1RF1RB_0LA1LA_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_15 : ~halts (TM_from_str "1RB1RF_1LC1LA_0RD0LB_---1LE_1RA1LB_1LB0RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_0LD0RB_---1RE_1LA1RB_1RB0LG_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_16 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_---1LE_0RG1RA_1LB0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_---1RE_0LG1LA_1RB0LE_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_17 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1LE1LD_1LA0RB_0RG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_1RE1RD_1RA0LB_0LG1LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3058_18 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE1LD_0LB0LG_1LA---_1LA0RF_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RE1RD_0RB0RG_1RA---_1RA0LF_0RD1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_19 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LA1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_20 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RF0LD_1LE0LC_0LC---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LF0RD_1RE0RC_0RC---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_21 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE0LG_1RA0RC_0RE---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE0RG_1LA0LC_0LE---_1RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_22 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LC0RD_1RA0LE_0RF0LD_1LD1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RC0LD_1LA0RE_0LF0RD_1RD1LC_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3058_23 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD1LD_1LE0LC_1RA0LD_0RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD1RD_1RE0RC_1LA0RD_0LE0LG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3058_24 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD1RA_0RE0LD_0LC1LF_1LB0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD1LA_0LE0RD_0RC1RF_1RB0LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
