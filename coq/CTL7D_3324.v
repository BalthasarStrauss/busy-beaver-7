(* CTL7D_3324.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3324) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_00 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RA0LB_1LB1RE_1RG0RF_1RA1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_1LA0RB_1RB1LE_1LG0LF_1LA1RE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_01 : ~halts (TM_from_str "1RB1LD_1LC1RD_0RA1LA_1RF0RE_1LC0LG_---0RG_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_0LA1RA_1LF0LE_1RC0RG_---0LG_0RA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_02 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA0LB_1LF1RE_0LF0RB_0RG1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA0RB_1RF1LE_0RF0LB_0LG1RE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_03 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LD1LC_0RA0LG_1RF1LE_1RB0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0RD1RC_0LA0RG_1LF1RE_1LB0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD1RA_0LF1LA_1RG0RC_0RA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD1LA_0RF1RA_1LG0LC_0LA0RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_05 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RF0RA_1RE1LA_---0LD_0RG1RC_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_0LF0LA_1LE1RA_---0RD_0LG1LC_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_06 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RD_1RG0LE_0LF0LA_0RB1LC_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA0LD_1LG0RE_0RF0RA_0LB1RC_0LF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_07 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RE_0RE0RA_1LE0LF_1LG1LD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LE_0LE0LA_1RE0RF_1RG1RD_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_08 : ~halts (TM_from_str "1RB1LD_1RC---_1LD0LC_1RA0LE_0LF0LC_1RF0RG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD0RC_1LA0RE_0RF0RC_1LF0LG_0LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_09 : ~halts (TM_from_str "1RB1LD_1RC---_1LD0LD_1RE0LC_0RF0RG_1LC0RA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD0RD_1LE0RC_0LF0LG_1RC0LA_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_10 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1LB0LE_1LB0LF_---0LG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0RA0LC_1RB0RE_1RB0RF_---0RG_1LC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_11 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LA0RF_0LG1LE_1LB---_1RC0RA_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RA0LF_0RG1RE_1RB---_1LC0LA_1RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_12 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RF_1LA0LE_1RA0LE_0LG0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_0RA1LF_1RA0RE_1LA0RE_0RG0LG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_13 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0RF_1RE0RC_1LA1LB_0RB1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD0LF_1LE0LC_1RA1RB_0LB1LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3324_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0LA_---0LC_1RE1RF_1LB0RG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0RA_---0RC_1LE1LF_1RB0LG_0RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_15 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD0RE_1LB0LA_1LE1RA_---1LG_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_0LD0LE_1RB0RA_1RE1LA_---1RG_0LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3324_16 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LF1LE_1LA1RB_0LG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RF1RE_1RA1LB_0RG0RB_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3324_17 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LF1LE_1LA1RB_1LG0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RF1RE_1RA1LB_1RG0RB_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_18 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_0LA0LE_0LF0LC_1LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_0RA0RE_0RF0RC_1RA1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_1RD1LC_0LA1LF_0LG---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_1LD1RC_0RA1RF_0RG---_0RE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_1LG0LE_1LA1LF_1LE0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RD1LB_1RG0RE_1RA1RF_1RE0RF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_21 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0LC0LA_1RF0RG_---0RE_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_0RC0RA_1LF0LG_---0LE_1RG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_22 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RG_0LB0LE_1LF0RA_1LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LG_0RB0RE_1RF0LA_1RA0RF_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_23 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD1LA_1LA1LE_0LG0LD_1RF1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD1RA_1RA1RE_0RG0RD_1LF1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3324_24 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LG_1LC0LE_0LC1LE_0RB1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RG_1RC0RE_0RC1RE_0LB1RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
