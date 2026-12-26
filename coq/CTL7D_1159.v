(* CTL7D_1159.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1159) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_00 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RE1LD_1LE0LG_0LF0LD_1LA0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_0LE1RD_1RE0RG_0RF0RD_1RA0LC_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_01 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RF1LD_0RE0LC_1RC0LE_1LC0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1LF1RD_0LE0RC_1LC0RE_1RC0LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1159_02 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD0RA_1LE0LF_1RA0LD_0LB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_1RD0LA_1RE0RF_1LA0RD_0RB0RG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_03 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1LF_1RA---_1LB1RD_1RG0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1RF_1LA---_1RB1LD_1LG0RB_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_04 : ~halts (TM_from_str "1RB0RE_0RC0RE_0LD1LF_1RC1LE_1RA0LC_1LG1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_0RD1RF_1LC1RE_1LA0RC_1RG1RC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_05 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RE_1LE0RA_1LF0LA_0LG---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LE_1RE0LA_1RF0RA_0RG---_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_06 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD1RD_1RE1LD_1LF0LB_0LC0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_0RD1LD_1LE1RD_1RF0RB_0RC0RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1159_07 : ~halts (TM_from_str "1RB0RE_1LB0RC_1RG1RD_1LE0LE_1RF1LD_0RD1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0LC_1LG1LD_1RE0RE_1LF1RD_0LD1LA_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1159_08 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_1RA0LC_1RF1RG_1RB1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_1LA0RC_1LF1LG_1LB1LA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_09 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RD1LB_1LE1RE_0LC0RF_1LF1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LD1RB_1RE1LE_0RC0LF_1RF1RG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_10 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RE1LD_1RA0LF_1RF1RA_1LG1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LE1RD_1LA0RF_1LF1LA_1RG1RD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_11 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD0LB_1LA0LG_1RA1RF_0RA0RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD0RB_1RA0RG_1LA1LF_0LA0LC_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1159_12 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA0LD_0LB0RG_0RA1RF_0RG---_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA0RD_0RB0LG_0LA1LF_0LG---_0LC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_13 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RE0LD_0LE1LB_1RA1RF_0LG1RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0LE0RD_0RE1RB_1LA1LF_0RG1LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1LA1LC_1RF0RG_---1RA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1RA1RC_1LF0LG_---1LA_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_15 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_0LE0LC_0RF1RB_1RG1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RB_0RE0RC_0LF1LB_1LG1RB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_16 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_0RA0LF_1RD0LD_0LG---_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RB_0LA0RF_1LD0RD_0RG---_0RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_17 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_0RA0LF_1RD1RB_0LG---_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RB_0LA0RF_1LD1LB_0RG---_0RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_18 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LG0RD_0RF0LE_1LD1RG_---1RA_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_1RG0LD_0LF0RE_1RD1LG_---1LA_0RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1159_19 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RE0LD_1LC1LG_1RA1RF_1RG---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LE0RD_1RC1RG_1LA1LF_1LG---_0LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_20 : ~halts (TM_from_str "1RB0RE_1LC0RD_---1LD_1RA0LF_1RG1RF_1RD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_---1RD_1LA0RF_1LG1LF_1LD0RD_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_21 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RD1LC_1LA0LD_---1RF_1RG0LC_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LD1RC_1RA0RD_---1LF_1LG0RC_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_22 : ~halts (TM_from_str "1RB0RE_1LC0RG_---1LD_1LE1LF_0LF0LG_0RG0LB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_---1RD_1RE1RF_0RF0RG_0LG0RB_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_23 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_1LB0LF_1RF1LC_1RD0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_1RB0RF_1LF1RC_1LD0LC_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1159_24 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RF0LD_0LE0LG_1RD0RF_1LA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LF0RD_0RE0RG_1LD0LF_1RA1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
