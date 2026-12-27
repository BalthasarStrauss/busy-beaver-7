(* CTL7D_3292.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3292) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_00 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RG_1LE1RE_1RA0LF_1LG1LE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LG_1RE1LE_1LA0RF_1RG1RE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_01 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD0RA_1LE---_0LA1LF_0LG0RE_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD0LA_1RE---_0RA1RF_0RG0LE_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_02 : ~halts (TM_from_str "1RB0LA_0RC0LD_0RD1RG_1LE---_0LF1LE_1RB0LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_0LD1LG_1RE---_0RF1RE_1LB0RE_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3292_03 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD1RF_1LB1RC_1RF1LA_1RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD1LF_1RB1LC_1LF1RA_1LB1LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_04 : ~halts (TM_from_str "1RB0LA_0RC1LB_1LD1RF_1LE0LE_1RB0LD_0RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_1RD1LF_1RE0RE_1LB0RD_0LG0LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3292_05 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LC0RB_0LE0RF_1LA0LG_---1RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_1RC0LB_0RE0LF_1RA0RG_---1LE_0RD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_06 : ~halts (TM_from_str "1RB0LA_0RC1LE_1RD---_1LB0RF_0LB0LE_1RG0RD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1LD---_1RB0LF_0RB0RE_1LG0LD_1LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD0RG_1RE---_0LF1LF_1LA1LE_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD0LG_1LE---_0RF1RF_1RA1RE_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_08 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA---_1LF0RG_1LA1RF_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA---_1RF0LG_1RA1LF_0LE1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_09 : ~halts (TM_from_str "1RB0LA_0RC1RG_0RD1RA_1LE1RD_0LF0LA_1LD---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_0LD1LA_1RE1LD_0RF0RA_1RD---_0RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_10 : ~halts (TM_from_str "1RB0LA_1LC0LC_1LE1RD_0RC1RC_0LA1LF_---1LG_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_1RE1LD_0LC1LC_0RA1RF_---1RG_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_11 : ~halts (TM_from_str "1RB0LA_1LC0RA_---0LD_1LE0LG_1RF1LE_1LG0RE_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LA_---0RD_1RE0RG_1LF1RE_1RG0LE_0LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3292_12 : ~halts (TM_from_str "1RB0LA_1LC0RC_0RE0LD_1LA1LD_1RG0RF_1RA1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0LE0RD_1RA1RD_1LG0LF_1LA1RA_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_13 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_0RE1RF_0LA1RG_---0RA_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_0LE1LF_0RA1LG_---0LA_0RB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RA0RD_1RC0LE_1LD0LF_1LG1LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LA0LD_1LC0RE_1RD0RF_1RG1RE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_15 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD1LC_0RE0LA_1RG1RF_0RD1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RD1RC_0LE0RA_1LG1LF_0LD1LE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3292_16 : ~halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1LB0LE_0RF1LB_0RG1RF_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_---1RA_1RB0RE_0LF1RB_0LG1LF_1LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_17 : ~halts (TM_from_str "1RB0LA_1LC1RB_1RE1RD_1LG0RC_0RF---_0LG1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_1LE1LD_1RG0LC_0LF---_0RG1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3292_18 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RB1RE_0RF1LA_0RG1RC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RA_1LB1LE_0LF1RA_0LG1LC_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_19 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_1LB1LE_1RG1RF_---0RC_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_1RB1RE_1LG1LF_---0LC_1LA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_20 : ~halts (TM_from_str "1RB0LA_1RC0LD_1RD1RF_1LE0RB_0LA1LD_1RD1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1LD1LF_1RE0LB_0RA1RD_1LD1LG_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3292_21 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD1RB_0RE0RA_1LF1LB_1LG0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_0LD1LB_0LE0LA_1RF1RB_1RG0LC_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_22 : ~halts (TM_from_str "1RB0LA_1RC0LG_1LD0RC_0LA1LE_---0LF_1LC1LG_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_1RD0LC_0RA1RE_---0RF_1RC1RG_1RC1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_23 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RE_1RF0LE_0RF1LD_0LG1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LE_1LF0RE_0LF1RD_0RG1RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3292_24 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0RG0LE_1RF1LE_0RG1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0LG0RE_1LF1RE_0LG1RD_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
