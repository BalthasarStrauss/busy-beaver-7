(* CTL7D_2396.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2396) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_00 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0RA1RE_0RF1RC_0LF0RG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_0LA1LE_0LF1LC_0RF0LG_1RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_01 : ~halts (TM_from_str "1RB---_1LC0RB_0RG1LD_0LE1LD_0LF0LD_1LA0LD_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LG1RD_0RE1RD_0RF0RD_1RA0RD_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_02 : ~halts (TM_from_str "1RB---_1LC0RB_1RG1LD_0LE0LD_1RE0RF_0LB0RC_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LG1RD_0RE0RD_1LE0LF_0RB0LC_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_03 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LC1RG_1RF0RG_1LG1RA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RE0RD_1RC1LG_1LF0LG_1RG1LA_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0RD_0LE1LD_1RF0LF_0RB0LG_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0LD_0RE1RD_1LF0RF_0LB0RG_0RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_05 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0LD_1LE0RF_1LF0LB_1LA1RD_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RG0RD_1RE0LF_1RF0RB_1RA1LD_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LE1LD_1LB0LA_0RF1LF_0LB1RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE1RD_1RB0RA_0LF1RF_0RB1LG_0RG1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LF0LD_1LA1LG_0RB1LA_1LG1LF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RF0RD_1RA1RG_0LB1RA_1RG1RF_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_08 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0LC_1RF1RF_1RG0LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0RC_1LF1LF_1LG0RG_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0RD_1LB1LD_1RA0LB_0LE0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RE0LD_1RB1RD_1LA0RB_0RE0LG_0LA1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2396_10 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_1RE0LE_1LB0RB_0LA1RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_1LE0RE_1RB0LB_0RA1LG_1LF0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_1LE0RB_0LB0LE_0LG1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RC_1RE0LB_0RB0RE_0RG1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_0LE0RG_1RA0LC_0RD1RC_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_0RE0LG_1LA0RC_0LD1LC_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LC0LD_1RE1LD_1RF1LG_1RA0RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RC0RD_1LE1RD_1LF1RG_1LA0LE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_14 : ~halts (TM_from_str "1RB---_1LC1LB_1RF0LD_1LE0LG_1LF1LE_1LA0RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LF0RD_1RE0RG_1RF1RE_1RA0LG_0LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_15 : ~halts (TM_from_str "1RB---_1LC1LC_0RE0RD_0RC0LB_1LE1LF_0LG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_0LE0LD_0LC0RB_1RE1RF_0RG0RA_1LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2396_16 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LB_1LE0RG_1LA1RG_0LD1RD_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RB_1RE0LG_1RA1LG_0RD1LD_1RB1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_17 : ~halts (TM_from_str "1RB---_1LC1RD_1RE0LD_0LE0LF_1LC1RA_1LD0RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LE0RD_0RE0RF_1RC1LA_1RD0LG_1LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_18 : ~halts (TM_from_str "1RB---_1LC1RE_1LF0LD_1RE0LF_0RB0RC_0RC1LG_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RF0RD_1LE0RF_0LB0LC_0LC1RG_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_19 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LE0LC_1RB0LC_1RB1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RE0RC_1LB0RC_1LB1LG_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_20 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE0LC_1RB0RD_0RG1RB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RD_1LE0RC_1LB0LD_0LG1LB_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_21 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_0RE1LE_0RG1RF_1RA0LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_0LE1RE_0LG1LF_1LA0RG_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_22 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_1LF1LC_0RG0LC_1RB1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LE_1RF1RC_0LG0RC_1LB1LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_23 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LB0LE_0LD0LD_1RG1RA_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1RB0RE_0RD0RD_1LG1LA_0LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2396_24 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RC_1LE0RB_1LF1LG_0LB1LF_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LC_1RE0LB_1RF1RG_0RB1RF_0RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
