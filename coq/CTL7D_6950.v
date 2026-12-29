(* CTL7D_6950.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6950) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_00 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RG_0RF0LE_1LD0LB_1LA1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LG_0LF0RE_1RD0RB_1RA1LF_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_01 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD0LF_1LE1RB_1LA1LC_---0LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD0RF_1RE1LB_1RA1RC_---0RG_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_02 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD---_1LA0LD_1RF0LE_1LD0LA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD---_1RA0RD_1LF0RE_1RD0RA_0LG0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6950_03 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---1LG_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---1RG_0LG0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_04 : ~halts (TM_from_str "1RB1LF_0RC1RA_0RD0LC_1LD1RE_0RE0LA_0LG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_0LD0RC_1RD1LE_0LE0RA_0RG0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_05 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0LB_1LE1LG_1LA1LE_0LE0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD0RB_1RE1RG_1RA1RE_0RE0RD_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_06 : ~halts (TM_from_str "1RB1LF_1LC---_0RE0LD_1RE0LF_1RF1RG_0LA0RE_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0LE0RD_1LE0RF_1LF1LG_0RA0LE_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RC_1LA0RE_1LG1RD_0LE1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LC_1RA0LE_1RG1LD_0RE1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_08 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD0RE_0LA0LC_1RB0LF_1LE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD0LE_0RA0RC_1LB0RF_1RE1LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LC0RD_1LG1RE_1LA1RF_0LD0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RC0LD_1RG1LE_1RA1LF_0RD0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6950_10 : ~halts (TM_from_str "1RB1LF_1RC0RF_0LD---_1LE0LE_0RA1LD_1RE0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_0RD---_1RE0RE_0LA1RD_1LE0LG_0LD1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_11 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0RC_1LA0RE_1LG1RD_0LE1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0LC_1RA0LE_1RG1LD_0RE1RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_12 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD1RF_1LE1RA_1LA1LD_0LG0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD1LF_1RE1LA_1RA1RD_0RG0LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6950_13 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0RC_0LE1RC_0RE1LA_0LD1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0LC_0RE1LC_0LE1RA_0RD1RF_0RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6950_14 : ~halts (TM_from_str "1RB1LG_1LC0LA_0LD0LC_1RE---_0RE1RF_1LA0LC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0RD0RC_1LE---_0LE1LF_1RA0RC_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_15 : ~halts (TM_from_str "1RB1LG_1LC0RD_---1LD_1RE1RD_1LA1RF_0RB0LA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_---1RD_1LE1LD_1RA1LF_0LB0RA_0RA1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_16 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LC_0RE0RF_0RA1RF_1LF0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RC_0LE0LF_0LA1LF_1RF0RB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_17 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD1RC_1LE0LF_---1LB_1RG1LF_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1LD1LC_1RE0RF_---1RB_1LG1RF_0RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_18 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LC0LD_1RA1RE_0RF0RA_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1RC0RD_1LA1LE_0LF0LA_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_19 : ~halts (TM_from_str "1RB1RA_1LB1LC_0RD1RE_0LG1LE_1RA0RF_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_0LD1LE_0RG1RE_1LA0LF_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_20 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1RG_1LE---_0LF1LF_1LA0LG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1LG_1RE---_0RF1RF_1RA0RG_0LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_21 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0RG1RE_---0LF_0LG0RD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0LG1LE_---0RF_0RG0LD_0LB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6950_22 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LC1LD_1RA0RE_0RG1LA_---0LD_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RC1RD_1LA0LE_0LG1RA_---0RD_0LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6950_23 : ~halts (TM_from_str "1RB1RA_1RC1LF_1LD1RE_1LB1LC_0RA0RB_0LD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RF_1RD1LE_1RB1RC_0LA0LB_0RD0RG_---0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6950_24 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0LF_1RF0LE_1RG0LD_0RC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0RF_1LF0RE_1LG0RD_0LC1LA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
