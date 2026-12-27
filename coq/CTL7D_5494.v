(* CTL7D_5494.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5494) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_00 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_---1RB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_---1LB_0LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_0RD1LE_1RB0LA_1RE1RE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_0LD1RE_1LB0RA_1LE1LE_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5494_02 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_0LB1LE_0LF0LD_1RA1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_0RB1RE_0RF0RD_1LA1RD_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_03 : ~halts (TM_from_str "1RB1LG_1RC1LA_0RD0RF_1LE---_0LE1RB_0RC0RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_0LD0LF_1RE---_0RE1LB_0LC0LG_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_04 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LF1RD_1LE0RC_0RF0LD_1LG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RG_1RF1LD_1RE0LC_0LF0RD_1RG0LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5494_05 : ~halts (TM_from_str "1RB1RA_0RC1LF_1LD0LE_1LE0LF_0RA1LC_1LG0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1RD0RE_1RE0RF_0LA1RC_1RG0LF_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_06 : ~halts (TM_from_str "1RB1RA_1LC---_1LD1RC_0RA1LE_0RG1LF_1RA0LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_1RD1LC_0LA1RE_0LG1RF_1LA0RG_0LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_07 : ~halts (TM_from_str "1RB1RA_1LC---_1LF1LD_0RA1RE_0LE1RF_1LE0RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_1RF1RD_0LA1LE_0RE1LF_1RE0LG_1RB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5494_08 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LD1LB_1RE0RD_1LA1RF_---0RG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1RD1RB_1LE0LD_1RA1LF_---0LG_1LD1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_09 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_0LG0LB_1RF0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LF1RD_0LA1RE_0RG0RB_1LF0LC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5494_10 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA0LD_0RE1LF_1LB1LF_1LE0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA0RD_0LE1RF_1RB1RF_1RE0RC_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5494_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1RD_0LD0RE_0RF---_0RC1LD_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RG1LD_0RD0LE_0LF---_0LC1RD_0RG1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LF1RD_1RA0LE_---1LD_1LG0RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RF1LD_1LA0RE_---1RD_1RG0LB_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_13 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LF1RD_0LB1LE_0RG0LD_0LE---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RF1LD_0RB1RE_0LG0RD_0RE---_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_14 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RE0LD_0RE1LG_0RF---_1RA0LE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1LE0RD_0LE1RG_0LF---_1LA0RE_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5494_15 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LG0LD_1RE0LC_1LF1LG_---0RA_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RG0RD_1LE0RC_1RF1RG_---0LA_0LA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_16 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RD1LB_0RA0RA_1RD0LF_0LG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1LD1RB_0LA0LA_1LD0RF_0RG0RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5494_17 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RF0LG_1RB0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LF0RG_1LB0LA_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5494_18 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LE0LD_0RB0LC_0RF0LG_1RB---_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RE0RD_0LB0RC_0LF0RG_1LB---_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5494_19 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LE0LD_0RB0LC_0RF0LG_1RB1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RE0RD_0LB0RC_0LF0RG_1LB1LA_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_20 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LF0LD_1LE0LG_1RF0RF_---0RB_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RF0RD_1RE0RG_1LF0LF_---0LB_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_21 : ~halts (TM_from_str "1RB1RA_1RC0LB_0RD1LC_1LE0RA_0LF---_0RC0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_0LD1RC_1RE0LA_0RF---_0LC0RG_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_22 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD0RA_---0LE_0RG1LF_1LG1LB_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD0LA_---0RE_0LG1RF_1RG1RB_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_23 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD1LC_0RE1LE_1RF0LE_1RA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0RD1RC_0LE1RE_1LF0RE_1LA0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5494_24 : ~halts (TM_from_str "1RB1RA_1RC1LA_0LD---_0RA1LE_0LG0RF_1LC1RG_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RA_0RD---_0LA1RE_0RG0LF_1RC1LG_0LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
