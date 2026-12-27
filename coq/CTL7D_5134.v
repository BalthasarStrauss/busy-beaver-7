(* CTL7D_5134.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5134) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5134_00 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RG0LD_0LE1LD_1RA1RF_1LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LG0RD_0RE1RD_1LA1LF_1RA0LA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_01 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD1LB_1LB0RA_1RA0LF_0LA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LD1RB_1RB0LA_1LA0RF_0RA0RG_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_02 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RD1RA_1LE1LA_0RA1LF_1LD---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LD1LA_1RE1RA_0LA1RF_1RD---_1RD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_03 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_0LC0RE_1LD1RG_0RD1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA0RD_0RC0LE_1RD1LG_0LD1LB_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_04 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD0LF_1RE0LD_0LC0RG_0RE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD0RF_1LE0RD_0RC0LG_0LE0RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5134_05 : ~halts (TM_from_str "1RB0RC_1RC1RC_1RD0RG_1LE1RD_1RA1LF_1LD0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LC_1LD0LG_1RE1LD_1LA1RF_1RD0RE_---1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5134_06 : ~halts (TM_from_str "1RB0RC_1RC1RC_1RD1RG_1LE1RD_1RA1LF_1LD0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LC_1LD1LG_1RE1LD_1LA1RF_1RD0RE_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_07 : ~halts (TM_from_str "1RB0RD_0LB1LC_1LD1LF_1RA0RE_1LD0LC_0LE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_1RD1RF_1LA0LE_1RD0RC_0RE1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_08 : ~halts (TM_from_str "1RB0RD_0LC1LF_1RE1LD_1LB0RC_1RA0RG_0LB0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RF_1LE1RD_1RB0LC_1LA0LG_0RB0LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_09 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD1LA_0LE0RG_0LA1LF_0LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD1RA_0RE0LG_0RA1RF_0RA0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_10 : ~halts (TM_from_str "1RB0RD_1LC0LA_1RD0LC_1LE1RF_1RG0LB_1RE---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RA_1LD0RC_1RE1LF_1LG0RB_1LE---_0LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_11 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE1LD_1LC0LE_1LB1RF_0RA0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LE1RD_1RC0RE_1RB1LF_0LA0RA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_12 : ~halts (TM_from_str "1RB0RD_1LC1LA_1LD0RB_0RE0LB_1RC1RF_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_1RD0LB_0LE0RB_1LC1LF_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_13 : ~halts (TM_from_str "1RB0RD_1LC1LC_1LE1LD_1LC0LB_0RF1LG_0RA1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1RE1RD_1RC0RB_0LF1RG_0LA1LF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_14 : ~halts (TM_from_str "1RB0RD_1LC1LC_1LE1LD_1LC0LB_0RF1RG_---1RE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1RE1RD_1RC0RB_0LF1LG_---1LE_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_15 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RE1LD_1LC0LB_1RF1LF_0RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LE1RD_1RC0RB_1LF1RF_0LA0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_16 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA1LB_---0RE_1RG0LF_1RG1RC_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA1RB_---0LE_1LG0RF_1LG1LC_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_17 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LA0LF_1RA0LE_1LC---_1LA1LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_1RA0RF_1LA0RE_1RC---_1RA1RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_18 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD0RG_1RA1LE_1LC0LF_1LD0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD0LG_1LA1RE_1RC0RF_1RD0LA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_19 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1LC_1LE0LC_1RF1RA_1RA0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1RC_1RE0RC_1LF1LA_1LA0LF_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5134_20 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RE1RD_1LB---_0RF1RG_1LE1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_1LE1LD_1RB---_0LF1LG_1RE1LG_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5134_21 : ~halts (TM_from_str "1RB0RE_1LC---_1LF1LD_0RE1LC_1RG0LB_1RG1LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RF1RD_0LE1RC_1LG0RB_1LG1RA_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_22 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1LD_1RA0LC_0LA1RF_1RA1LF_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RG1RD_1LA0RC_0RA1LF_1LA1RF_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_23 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RA0LD_1RC1LB_0RC0LB_1RA0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1LA0RD_1LC1RB_0LC0RB_1LA0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5134_24 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE0LD_0LB1LA_0RF0LD_1RG---_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE0RD_0RB1RA_0LF0RD_1LG---_0LD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
