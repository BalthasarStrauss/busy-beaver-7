(* CTL7D_3970.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3970) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_00 : ~halts (TM_from_str "1RB1LF_0LC1LC_0RE1LD_1LC0LA_0RA1RE_1LG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_0LE1RD_1RC0RA_0LA1LE_1RG0LD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_01 : ~halts (TM_from_str "1RB1LF_0LC1RB_1LE1RD_0RC1RD_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LB_1RE1LD_0LC1LD_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_02 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LF0RD_1LA1LE_1LC0LG_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_1RF0LD_1RA1RE_1RC0RG_1LG0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_03 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD1LF_1LE0RB_0LA---_1LC0LG_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD1RF_1RE0LB_0RA---_1RC0RG_0RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_04 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD1RA_1RE---_0LA1LG_1RE0LA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD1LA_1LE---_0RA1RG_1LE0RA_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_05 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1RA_0LE---_0RF1LF_1LG0LA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD1LA_0RE---_0LF1RF_1RG0RA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3970_06 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LB1RD_1LE1RA_0RA0LD_0LG---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RB1LD_1RE1LA_0LA0RD_0RG---_1RC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_07 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RB_0RE0LF_1RC0RG_0LA1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LB_0LE0RF_1LC0LG_0RA1RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_08 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RB1RD_0RB0RE_0LD1RF_1RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LB1LD_0LB0LE_0RD1LF_1LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3970_09 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_0LE1LF_1RD1LC_1LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LA0RD_0RE1RF_1LD1RC_1RG1LB_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3970_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LA_---1RE_1RB0RA_1RD0LG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RA_---1LE_1LB0LA_1LD0RG_0LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE0LD_0RB1LA_1LA0RC_1LG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE0RD_0LB1RA_1RA0LC_1RG0RC_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_0RE0LD_1LA1RE_0LC1LG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_0LE0RD_1RA1LE_0RC1RG_0RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1RB0LA_1LA1RE_1LD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_1LB0RA_1RA1LE_1RD1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LB_1LA0LC_1LC1RA_0LG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1RB_1RA0RC_1RC1LA_0RG1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_15 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LB_1LE0LF_0RA0LB_1RG---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1RB_1RE0RF_0LA0RB_1LG---_1RE0LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_16 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LD1LB_1LE0LG_1LF0RB_1LA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_0RD1RB_1RE0RG_1RF0LB_1RA0LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_17 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RA1RD_0RB1LE_---0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LA1LD_0LB1RE_---0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3970_18 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD1LC_1RE0RE_1LA1RE_1RD0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD1RC_1LE0LE_1RA1LE_1LD0RA_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_19 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF0LD_1LA---_0RA0LG_0LE0LC_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RF0RD_1RA---_0LA0RG_0RE0RC_1LE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_20 : ~halts (TM_from_str "1RB1LF_1LC1RF_0LE0LD_1LB1LD_0RA1RB_0RG1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_0RE0RD_1RB1RD_0LA1LB_0LG1LE_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_21 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LA_1RE1LD_1RF0LA_1RG0LF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RA_1LE1RD_1LF0RA_1LG0RF_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_22 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RF_1LB1RA_0LB1LE_0RG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LF_1RB1LA_0RB1RE_0LG0RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_23 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LA_0RE0LE_1LC1RB_1LF0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0RA_0LE0RE_1RC1LB_1RF0RG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3970_24 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LE_1LC0RA_1LC0LA_0LC0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD0RE_1RC0LA_1RC0RA_0RC0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
