(* CTL7D_1076.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1076) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1LF_0RF0RD_1RG1RE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1RF_0LF0LD_1LG1LE_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_01 : ~halts (TM_from_str "1RB---_0LC0LC_1LE0RD_1RC0LF_1RG0LF_1LB1RA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1RE0LD_1LC0RF_1LG0RF_1RB1LA_1LF1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_02 : ~halts (TM_from_str "1RB---_0LC0LD_1RG0RD_1LE0LE_1RF1LD_0RG1RC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LG0LD_1RE0RE_1LF1RD_0LG1LC_1RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_03 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LC_0RE0RD_1LF0RG_1LF0LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1LD1RC_0LE0LD_1RF0LG_1RF0RG_1LA1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_04 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_0LE0LG_0RA1RF_1RG0RA_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD1RC_0RE0RG_0LA1LF_1LG0LA_0RC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1076_05 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_1RE0LB_1RB0RF_0RE1RA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_1LE0RB_1LB0LF_0LE1LA_0LD0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_06 : ~halts (TM_from_str "1RB---_0LC1LB_0RD1LA_1RE0RE_1RF1LE_1LG1RD_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0LD1RA_1LE0LE_1LF1RE_1RG1LD_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1076_07 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1LD_1LC0LG_1LF0LA_1RG1RD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RE1RD_1RC0RG_1RF0RA_1LG1LD_0LB0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_08 : ~halts (TM_from_str "1RB---_0LC1LE_0LD1LC_1RA0LG_0RG1RF_0RA0RC_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_0RD1RC_1LA0RG_0LG1LF_0LA0LC_1LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_09 : ~halts (TM_from_str "1RB---_0LC1LE_1RF1LD_1RB0LC_1LC1LB_0RG0LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1LF1RD_1LB0RC_1RC1RB_0LG0RE_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_10 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1LC_0RE0LG_1RF0LF_1RA1RD_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RD1RC_0LE0RG_1LF0RF_1LA1LD_1RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LC0RB_0LE0RB_1RA1LF_1LG1LE_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RC0LB_0RE0LB_1LA1RF_1RG1RE_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_12 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LA_0RE1RG_1LF1RF_0LB0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RA_0LE1LG_1RF1LF_0RB0LE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1076_13 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RF_1LE0RB_0LF1LD_1RA0LG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LF_1RE0LB_0RF1RD_1LA0RG_0RE1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_14 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_0LE0RG_0LC1LF_1RE0LB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RC_0RE0LG_0RC1RF_1LE0RB_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_15 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_0LE0RB_1LC1LE_1LD0LA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RF_0RE0LB_1RC1RE_1RD0RA_0LA1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_16 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RF_1LE0RD_1LG1LF_0RG0LB_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0RD1LF_1RE0LD_1RG1RF_0LG0RB_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_17 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LC_1LE0RF_0LF0LE_1LC1RG_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RC_1RE0LF_0RF0RE_1RC1LG_1LF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_18 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RC_1LE1RG_1LF0LE_1RG0LF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0LC_1RE1LG_1RF0RE_1LG0RF_1LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_19 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LD_1LE0LC_1RF0LC_0RB0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RD_1RE0RC_1LF0RC_0LB0LG_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_20 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RB_0LE0LF_1RA1RF_1LG0LC_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LB_0RE0RF_1LA1LF_1RG0RC_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_21 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1RB_0RE0LF_1RF1RA_1LG0LD_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD1LB_0LE0RF_1LF1LA_1RG0RD_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_22 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RE_1LB0LD_0RF1RG_1RB1RA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1LE_1RB0RD_0LF1LG_1LB1LA_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_23 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RF_1LE0LA_1LC0LG_1LB0LD_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LF_1RE0RA_1RC0RG_1RB0RD_0LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1076_24 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1LA_1RE0LE_0LB1RG_0LC0LD_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1RA_1LE0RE_0RB1LG_0RC0RD_1RE0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
