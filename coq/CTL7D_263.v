(* CTL7D_263.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 263) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_00 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_1RB1RE_1RF0RG_0RB---_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_1LB1LE_1LF0LG_0LB---_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_01 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_1RB1RE_1RF0RG_0RB---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_1LB1LE_1LF0LG_0LB---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_02 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_1RB1RE_1RF0RG_0RB---_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_1LB1LE_1LF0LG_0LB---_0RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_03 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_1RB1RE_1RF0RG_0RB---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_1LB1LE_1LF0LG_0LB---_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_04 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_1RB1RE_1RF0RG_0RB---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_1LB1LE_1LF0LG_0LB---_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_05 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_1RB1RE_1RF0RG_0RB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_1LB1LE_1LF0LG_0LB---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_06 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_1RB1RE_1RF0RG_0RB---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_1LB1LE_1LF0LG_0LB---_1LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_07 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_1RB1RE_1RF0RG_0RB---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_1LB1LE_1LF0LG_0LB---_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_08 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_1RB1RE_1RF0RG_0RB---_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_1LB1LE_1LF0LG_0LB---_1LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_09 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_1RB1RE_1RF0RG_0RB---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_1LB1LE_1LF0LG_0LB---_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_10 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_11 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_12 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RA1RD_0RG1LE_---0LF_0LG1LB_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1LA1LD_0LG1RE_---0RF_0RG1RB_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_13 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LG0RD_1LE1LD_0LF0RF_1RA0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_0RG0LD_1RE1RD_0RF0LF_1LA0RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_14 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LA0RD_0RE1RC_1LF1RF_1LG---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_1RA0LD_0LE1LC_1RF1LF_1RG---_1RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_15 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LA0RD_0RE1RC_1LG1RF_1LG---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_1RA0LD_0LE1LC_1RG1LF_1RG---_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_16 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LD1RC_0LE0LD_0LF1LB_1RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_1RD1LC_0RE0RD_0RF1RB_1LF1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_17 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LE1LD_1LA1LC_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_1RE1RD_1RA1RC_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_18 : ~halts (TM_from_str "1RB0LC_1LC0LF_1RD0LD_1LB0LE_0LG1RF_1RE0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1LD0RD_1RB0RE_0RG1LF_1LE0LA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_19 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RD1RC_1LE1RF_0LB0LE_1RF0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1LD1LC_1RE1LF_0RB0RE_1LF0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_263_20 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RD1LD_0RE1LF_1LA1RD_1RA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_0LD1RD_0LE1RF_1RA1LD_1LA0RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_21 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE0LD_1LC1LF_1LA1RC_0LC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE0RD_1RC1RF_1RA1LC_0RC0RG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_22 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE1LD_0LE1LG_0LF0LA_0RG---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE1RD_0RE1RG_0RF0RA_0LG---_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_23 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE1LD_0LE1LG_1LF0LA_1RB---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE1RD_0RE1RG_1RF0RA_1LB---_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_24 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD0LB_0RE1LB_---0RF_0LA1RG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD0RB_0LE1RB_---0LF_0RA1LG_1RG1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
