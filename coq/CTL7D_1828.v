(* CTL7D_1828.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1828) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_00 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LG_0LA0RF_0RA1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_1LE0RD_1RA0RG_0RA0LF_0LA1RC_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_01 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RB1LD_0LE0LA_1LC1LE_1RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LB1RD_0RE0RA_1RC1RE_1LG1LB_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_02 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LC_1LE0RC_0RF1RA_1RD1RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RC_1RE0LC_0LF1LA_1LD1LG_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_03 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_1RE0LC_1RB1RF_1LA0RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_1LE0RC_1LB1LF_1RA0LG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_04 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1RG_1LE1LD_1RA1RF_0RC0LA_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD1LG_1RE1RD_1LA1LF_0LC0RA_0LE1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_05 : ~halts (TM_from_str "1RB1LC_0RC0LB_1LD0LG_0LE---_1RF1LA_0RG0RF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RB_1RD0RG_0RE---_1LF1RA_0LG0LF_1RB0LE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1828_06 : ~halts (TM_from_str "1RB1LC_0RC0LD_1RD1LA_1RE0LC_0RF---_0RG1RB_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RD_1LD1RA_1LE0RC_0LF---_0LG1LB_1RG0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_07 : ~halts (TM_from_str "1RB1LC_0RC0RA_1RD1LF_0RE1RF_1LC---_1LA1RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LA_1LD1RF_0LE1LF_1RC---_1RA1LG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_08 : ~halts (TM_from_str "1RB1LC_0RC0RA_1RD1LF_1RE1RF_1LB---_1LA1RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LA_1LD1RF_1LE1LF_1RB---_1RA1LG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_09 : ~halts (TM_from_str "1RB1LC_0RC0RC_1RD0LE_1LE1RD_1LF1LA_1RG1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LC_1LD0RE_1RE1LD_1RF1RA_1LG1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_10 : ~halts (TM_from_str "1RB1LC_0RC1RE_1RD0LF_1RE1RA_1LA0RF_1RG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1LD0RF_1LE1LA_1RA0LF_1LG0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_11 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RD_0RE1LG_0RC1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LD_0LE1RG_0LC1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_12 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LE_1RA1RE_0LA0RF_1RG---_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RE_1LA1LE_0RA0LF_1LG---_1LE0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1828_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LB_0LE0LG_0RF1RB_1RB0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RB_0RE0RG_0LF1LB_1LB0RE_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_1RB1RD_---0LA_1RD0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_1LB1LD_---0RA_1LD0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1828_15 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD1LF_1RA1RE_1RG0RC_0RA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD1RF_1LA1LE_1LG0LC_0LA0RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_16 : ~halts (TM_from_str "1RB1LC_1LA1RA_0LD1LA_1RE1LC_0RF0RG_---1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LA_0RD1RA_1LE1RC_0LF0LG_---1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_17 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LA_---0LE_0LE1RF_0RG0RC_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RA_---0RE_0RE1LF_0LG0LC_1RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_18 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD1LF_1RG0RE_0LA1RA_0RG0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD1RF_1LG0LE_0RA1LA_0LG0LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_19 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RE0LE_0LA1RF_0RG---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LE0RE_0RA1LF_0LG---_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_20 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LE_0RF0RE_1RG1LA_1LC0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RE_0LF0LE_1LG1RA_1RC0LC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_21 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LG_0RF0LE_0RE0RC_1RB---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RG_0LF0RE_0LE0LC_1LB---_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_22 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_0LE0RB_1LA0LG_0RD1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_0RE0LB_1RA0RG_0LD1LB_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1828_23 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1LF1RA_1RA0LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1RF1LA_1LA0RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1828_24 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA1LD_1LC0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RF0RD_1LA1RD_1RC0LF_1LG1RF_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
