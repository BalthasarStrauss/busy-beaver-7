(* CTL7D_4451.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4451) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4451_00 : ~halts (TM_from_str "1RB---_0LC0RD_1LA1LB_0RD0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RA1RB_0LD0LE_1RF0RB_0RF1RG_1RB0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4451_01 : ~halts (TM_from_str "1RB---_0LC0RG_1LA1RD_1LE0LB_0LE1LF_1LB0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RA1LD_1RE0RB_0RE1RF_1RB0RF_0LG0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_02 : ~halts (TM_from_str "1RB---_0LC0RG_1LC1LD_1LE0LG_0RF0LA_0RB1RB_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RC1RD_1RE0RG_0LF0RA_0LB1LB_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_03 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RF_1LE1LG_0LE1RF_1LB0LB_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LF_1RE1RG_0RE1LF_1RB0RB_0RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_04 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LF_0LD1LE_1RC1LA_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RF_0RD1RE_1LC1RA_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_05 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LD_1RE1LA_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RD_1LE1RA_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_06 : ~halts (TM_from_str "1RB---_1LC0LD_1LF0LD_1LA1RE_0RE0RB_0RG0LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RF0RD_1RA1LE_0LE0LB_0LG0RF_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_07 : ~halts (TM_from_str "1RB---_1LC0LG_1LA0LD_1LE1RF_0RD0LF_0RB0RF_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RA0RD_1RE1LF_0LD0RF_0LB0LF_1RG1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_08 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RE1LG_0RA0RF_1RF1RB_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_1LE1RG_0LA0LF_1LF1LB_0LG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LF1LD_0LE0LD_1RC1RG_0RF0RA_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RF1RD_0RE0RD_1LC1LG_0LF0LA_1LG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_10 : ~halts (TM_from_str "1RB---_1RC0LA_1LD1RE_0LF1LB_0RE0RC_0LF1LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD1LE_0RF1RB_0LE0LC_0RF1RG_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_11 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RC_0RE1RA_1LA1RF_1RA1LG_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LC_0LE1LA_1RA1LF_1LA1RG_0RB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_12 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LF_0LD1LE_1LA0LE_1LB1RG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0RF_0RD1RE_1RA0RE_1RB1LG_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_13 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RE_1LE0LC_0RE0LB_1RE0LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0LE_1RE0RC_0LE0RB_1LE0RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_14 : ~halts (TM_from_str "1RB0LA_0LC0LG_1LG1LD_0RD1RE_1RF1RA_0RB0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RG_1RG1RD_0LD1LE_1LF1LA_0LB0LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4451_15 : ~halts (TM_from_str "1RB0LA_0LC1LC_1RE1LD_0LC---_0RE0RF_1LG0LB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RC_1LE1RD_0RC---_0LE0LF_1RG0RB_0RG1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4451_16 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LC0LD_1LA1LG_1RF0LC_1LE1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_1RC0RD_1RA1RG_1LF0RC_1RE1LC_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_17 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LE0LD_1RD0RB_---1RB_0RG1LA_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RE0RD_1LD0LB_---1LB_0LG1RA_0LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_18 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RD0LD_1RE1LF_0RE0RB_1RG1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1LD0RD_1LE1RF_0LE0LB_1LG1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_19 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LE1LD_1RE---_1LA0RF_0RF0RB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RE1RD_1LE---_1RA0LF_0LF0LB_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_20 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RB0LD_1RE---_0RE1RF_1LG0RG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LB0RD_1LE---_0LE1LF_1RG0LG_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_21 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RF0LD_1RE---_0RE0RB_0RE1LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LF0RD_1LE---_0LE0LB_0LE1RG_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_22 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0RG_1LF0LE_1LA0LC_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0LG_1RF0RE_1RA0RC_1LG---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_23 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0LE_1LE0LD_1RC1LA_0RF1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0RE_1RE0RD_1LC1RA_0LF1LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4451_24 : ~halts (TM_from_str "1RB0LB_1RC0LF_0RD---_1RE---_1LF1RG_0LA1LA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_0LD---_1LE---_1RF1LG_0RA1RA_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
