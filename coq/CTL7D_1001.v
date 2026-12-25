(* CTL7D_1001.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1001) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_00 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD0RF_0LE---_0LA1LE_0RB0LA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_0RD0LF_0RE---_0RA1RE_0LB0RA_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_01 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0RA_0RE---_1LF0LE_0LA1LG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0LA_0LE---_1RF0RE_0RA1RG_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_02 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD---_0LE0LC_1LA0LF_0RB0RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1RD---_0RE0RC_1RA0RF_0LB0LG_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_03 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD---_1LE1RB_0LF1LF_0RA0LE_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD---_1RE1LB_0RF1RF_0LA0RE_0LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_04 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RG_1LE0LF_1LF1LA_1LG---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LG_1RE0RF_1RF1RA_1RG---_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_05 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LC0LA_1LA0LA_0RD1RF_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1RC0RA_1RA0RA_0LD1LF_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_06 : ~halts (TM_from_str "1RB1LD_0RC1RA_0LD1RF_1LE0LA_0RC0LE_0RG---_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_0RD1LF_1RE0RA_0LC0RE_0LG---_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1001_07 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD1RE_1LB0LA_1RF0RC_0RG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD1LE_1RB0RA_1LF0LC_0LG1LC_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1001_08 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD1RE_1LB0LA_1RF0RC_0RG1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD1LE_1RB0RA_1LF0LC_0LG1LC_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1001_09 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD1RE_1LB0LA_1RF0RC_0RG1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD1LE_1RB0RA_1LF0LC_0LG1LC_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_10 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD0RC_1LE1LD_1LF---_1LG0LA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD0LC_1RE1RD_1RF---_1RG0RA_1RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_11 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0LG_1RD1RE_1LA0LF_0LC1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0RG_1LD1LE_1RA0RF_0RC1RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_12 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RA_0LE---_1LG1LF_0RA0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LA_0RE---_1RG1RF_0LA0RC_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_13 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RF_1LE0LG_1LF1RF_1RC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LF_1RE0RG_1RF1LF_1LC0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_14 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RG_1LE1LA_---1LF_1LA0LF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LG_1RE1RA_---1RF_1RA0RF_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_15 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RB_1LE1LA_1LB1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LB_1RE1RA_1RB1RF_0RD0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_16 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RD_1LE0LG_0LA1LF_1LE0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LD_1RE0RG_0RA1RF_1RE0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1001_17 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD0LC_1LE1RC_0LG0LF_0RE0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD0RC_1RE1LC_0RG0RF_0LE0LA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1001_18 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD0RG_1LE0LD_0LF0RA_0RA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD0LG_1RE0RD_0RF0LA_0LA0RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1001_19 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD1RE_1LA0LA_1RF0RG_1LE1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD1LE_1RA0RA_1LF0LG_1RE1LD_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_20 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD1RF_0LE1LD_1LA1LE_1RG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD1LF_0RE1RD_1RA1RE_1LG0RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_21 : ~halts (TM_from_str "1RB1LD_0RC1RC_0RD1LG_1RE1LA_1LA1RF_0RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_0LD1RG_1LE1RA_1RA1LF_0LA0RA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_22 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA0RE_0LE0LA_1RB0RF_1RG1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA0LE_0RE0RA_1LB0LF_1LG1RF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_23 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD0RB_0LE0LG_1LA0LF_1RE---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RD0LB_0RE0RG_1RA0RF_1LE---_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1001_24 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD0RB_0LE0LG_1LA1LF_0LB---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RD0LB_0RE0RG_1RA1RF_0RB---_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
