(* CTL7D_3019.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3019) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_00 : ~halts (TM_from_str "1RB1LF_0RC1RC_0RD0LG_1RE0RF_1LA1LA_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_0LD0RG_1LE0LF_1RA1RA_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_01 : ~halts (TM_from_str "1RB1LF_1LC---_1LD0LD_0RE0LC_1LB1RF_1RD1RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RD0RD_0LE0RC_1RB1LF_1LD1LG_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_02 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RB1RD_1RE1LD_1LA0RD_1LG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LB1LD_1LE1RD_1RA0LD_1RG0RB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_03 : ~halts (TM_from_str "1RB1LF_1LC0LA_1LD1RD_1RE1LD_1LA0RD_1LG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1RD1LD_1LE1RD_1RA0LD_1RG0RB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3019_04 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0RD_---1RE_0LA1RG_1RF1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LA0LD_---1LE_0RA1LG_1LF1RG_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RD0LC_0LE0LA_1LA1RE_1LG1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LD0RC_0RE0RA_1RA1LE_1RG1RD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3019_06 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LG1LD_1RE0RG_---0RA_1LF1RB_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RG1RD_1LE0LG_---0LA_1RF1LB_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD0LC_0RE---_1LA1RE_0LC1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RD0RC_0LE---_1RA1LE_0RC1RG_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_08 : ~halts (TM_from_str "1RB1LF_1LC1RF_0RE0LD_1LC1LE_1LD1RA_1LC1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_0LE0RD_1RC1RE_1RD1LA_1RC1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_09 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RE_1LB1RA_1RF0LA_0LG1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD0LE_1RB1LA_1LF0RA_0RG1LE_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_10 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LF_1RE0RG_1LC1RB_1LC0LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RF_1LE0LG_1RC1LB_1RC0RA_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_11 : ~halts (TM_from_str "1RB1LF_1RC0LD_0LD0RB_1LB1RE_1LA1RG_1LD0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_0RD0LB_1RB1LE_1RA1LG_1RD0RB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RA_1RE0LD_1LA1RG_1LD0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LA_1LE0RD_1RA1LG_1RD0RA_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LD_1LE1RA_1LA0LE_0LG0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD0RD_1RE1LA_1RA0RE_0RG0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_14 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0RA_0RG0LE_1RA1LE_0LA1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0LA_0LG0RE_1LA1RE_0RA1RD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_15 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LC_1RE1RB_0LA---_0LB1LC_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RC_1LE1LB_0RA---_0RB1RC_1RF1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_16 : ~halts (TM_from_str "1RB1LF_1RC1RC_0RD0LA_1LE1RG_1LA0RD_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_0LD0RA_1RE1LG_1RA0LD_1LG0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_17 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0LG_0LE1LE_1LF1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1LD0RG_0RE1RE_1RF1RE_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3019_18 : ~halts (TM_from_str "1RB1LG_0LC0LC_1LD1LB_0RE1RF_1RA1RD_---1RE_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RC_1RD1RB_0LE1LF_1LA1LD_---1LE_0RB1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_19 : ~halts (TM_from_str "1RB1LG_0LC1LD_---0RD_1LE1RG_1LF1LG_1RB0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_---0LD_1RE1LG_1RF1RG_1LB0RE_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_20 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD---_0LE0LD_1RE0RF_1LC1LA_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD---_0RE0RD_1LE0LF_1RC1RA_0RF0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_21 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RF_0LD0LE_1RA0LA_1LF0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LF_0RD0RE_1LA0RA_1RF0RE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_22 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD0LA_1RE1LF_1LD0RA_1RE0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_0RD0RA_1LE1RF_1RD0LA_1LE0RD_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_23 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD1LF_1RE1RG_1RF0RB_1LA---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD1RF_1LE1LG_1LF0LB_1RA---_1LE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3019_24 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
