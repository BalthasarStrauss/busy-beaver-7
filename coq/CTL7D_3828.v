(* CTL7D_3828.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3828) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0RE0LC_0LF---_1RA1RB_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LE0RD_0LE0RC_0RF---_1LA1LB_0LF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_01 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RG_1LE1RA_1LF0LF_1RC0LE_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0LD1LG_1RE1LA_1RF0RF_1LC0RE_0LE1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_02 : ~halts (TM_from_str "1RB0RE_1RC0RD_1RD1LB_1LE0LF_1RA0LD_1LG1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1LD1RB_1RE0RF_1LA0RD_1RG1RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3828_03 : ~halts (TM_from_str "1RB0RE_1RC1LB_1LD1LC_1RE0LB_0RF1RA_0RA0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1RD1RC_1LE0RB_0LF1LA_0LA0LG_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3828_04 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD0RA_0RG0LE_1RD1LF_0LE0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD0LA_0LG0RE_1LD1RF_0RE0RB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_05 : ~halts (TM_from_str "1RB0RF_0LC0LA_0LE1LD_1LE---_0RA0LB_0LG1RE_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RA_0RE1RD_1RE---_0LA0RB_0RG1LE_1LF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_06 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD1LC_1RE0LD_1RA0RG_1RC1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1LD1RC_1LE0RD_1LA0LG_1LC1RE_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_07 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RG1RD_1LE---_1LF0LF_1RA0LE_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1LG1LD_1RE---_1RF0RF_1LA0RE_0RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_08 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1LC_1LE1LG_1RB1RA_1LB0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1RD1RC_1RE1RG_1LB1LA_1RB0RC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE0LE_1RB0LD_0LG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE0RE_1LB0RD_0RG0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3828_10 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA0LC_1RE1LB_1LF1RA_---0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA0RC_1LE1RB_1RF1LA_---0RG_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_11 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LD_1LE0LC_1RA0LD_1LA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RD_1RE0RC_1LA0RD_1RA1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_12 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD1RA_1LB0RB_0LB1RF_1LG0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD1LA_1RB0LB_0RB1LF_1RG0LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_13 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD1LA_1RE1LG_1LC0LA_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RG_1RD1RA_1LE1RG_1RC0RA_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_14 : ~halts (TM_from_str "1RB0RF_0RC1LG_1RD0LD_0RE1LG_1LF1RD_1LA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RG_1LD0RD_0LE1RG_1RF1LD_1RA1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3828_15 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LC1RD_1RA1LE_1LB0LE_1RA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RC1LD_1LA1RE_1RB0RE_1LA1LG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_16 : ~halts (TM_from_str "1RB0RF_1LC---_0RG0LD_1LE0LA_0LF0RF_1RC1RB_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LG0RD_1RE0RA_0RF0LF_1LC1LB_1LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3828_17 : ~halts (TM_from_str "1RB0RF_1LC0LB_---1LD_1LE1RB_1RA1LF_1LG1RA_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_---1RD_1RE1LB_1LA1RF_1RG1LA_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3828_18 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA0RD_0RG1RE_1LB1RC_1LF1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LA0LD_0LG1LE_1RB1LC_1RF1RB_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_19 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LA1LD_1RE0LC_1RA1RD_0RD0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RA1RD_1LE0RC_1LA1LD_0LD0LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_20 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RD0LB_1RA0RC_1RG1LB_1RA---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LD0RB_1LA0LC_1LG1RB_1LA---_1LE0LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_21 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RG1LD_1LE0LD_1LA---_1LC0RC_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LG1RD_1RE0RD_1RA---_1RC0LC_0LB1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_22 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LE0LD_0RE1LG_1LF1LB_1RA0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RE0RD_0LE1RG_1RF1RB_1LA0RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3828_23 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LE1LD_0LC0LG_1LF1LC_0RA1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RE1RD_0RC0RG_1RF1RC_0LA1LA_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3828_24 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_1LE0LE_1RB0LF_1RB0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA0RD_1RE0RE_1LB0RF_1LB0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
