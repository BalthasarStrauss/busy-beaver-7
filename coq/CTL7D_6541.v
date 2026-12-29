(* CTL7D_6541.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6541) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6541_00 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RD_1LB0RG_1LF0LC_0RG0LB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LD_1RB0LG_1RF0RC_0LG0RB_1LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_01 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_0LE1RF_0LB1LE_1RB0RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_0RE1LF_0RB1RE_1LB0LG_0LA0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_02 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RF_0RG0LF_1LE0LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LF_0LG0RF_1RE0RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_03 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1LE0LB_0RF0LD_1LG1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1RE0RB_0LF0RD_1RG1LA_0RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_04 : ~halts (TM_from_str "1RB---_1LB1LC_0LD1LF_1LE1LB_1LA0RG_0RE0LC_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_0RD1RF_1RE1RB_1RA0LG_0LE0RC_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_05 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1RD_1RE0RD_1RF1RA_1LB1RD_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD1LD_1LE0LD_1LF1LA_1RB1LD_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1LA0LF_0RB1RF_1LG1RC_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1RA0RF_0LB1LF_1RG1LC_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_07 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_1RE0LF_1RB0RG_0RG1LE_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RA0RD_1LE0RF_1LB0LG_0LG1RE_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_08 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1LE1LD_0LA0RB_1RG1LB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LF_1RE1RD_0RA0LB_1LG1RB_0LA1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_09 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1LE1LD_0RC0RB_1RG1LB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LF_1RE1RD_0LC0LB_1LG1RB_0LA1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6541_10 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RF_1RE0RG_1LB0LD_0LB1RA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LF_1LE0LG_1RB0RD_0RB1LA_1LF1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6541_11 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_1LE0LD_0LF0LF_1RA1LG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_1RE0RD_0RF0RF_1LA1RG_0RD0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_12 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RE_1LC0LG_1RG0LF_1LE0LC_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LE_1RC0RG_1LG0RF_1RE0RC_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6541_13 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RB_1LB0RG_0RF0LF_1LE1LB_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LB_1RB0LG_0LF0RF_1RE1RB_1RF0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_14 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0LF_0RE0LB_1LB0LG_0LC1LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0RF_0LE0RB_1RB0RG_0RC1RF_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6541_15 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RC_1LE0LE_0LF1RA_1RA1LB_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LC_1RE0RE_0RF1LA_1LA1RB_1LE0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_16 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LE_0RG1LE_1LB0RF_1RB0LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RE_0LG1RE_1RB0LF_1LB0RG_1RC0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_17 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RA1LC_1LB0RC_0RG0LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_0LA1RC_1RB0LC_0LG0RD_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_18 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1LE1RE_0LF0RD_1RB0LE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1RE1LE_0RF0LD_1LB0RE_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_19 : ~halts (TM_from_str "1RB0LA_0RC0RD_0LD1RE_1LA0RG_1RF---_1RD1LB_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0RD1LE_1RA0LG_1LF---_1LD1RB_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_20 : ~halts (TM_from_str "1RB0LB_1LC0LE_---0LD_1LA1RF_1LD1RA_0RG1LB_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_---0RD_1RA1LF_1RD1LA_0LG1RB_0LD1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6541_21 : ~halts (TM_from_str "1RB0LB_1LC1RC_0LE0LD_0LB1RE_0LF1LB_1RG0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0RE0RD_0RB1LE_0RF1RB_1LG0LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6541_22 : ~halts (TM_from_str "1RB0LC_0LC0LA_1RD1LA_1RE---_1RA0RF_1RG0RD_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RA_1LD1RA_1LE---_1LA0LF_1LG0LD_1RE1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6541_23 : ~halts (TM_from_str "1RB0LC_0LC1RB_---1RD_0RE0LG_1RF1RA_1LG0RC_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LB_---1LD_0LE0RG_1LF1LA_1RG0LC_1RD1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6541_24 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1LA_0RA0RF_1RG---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA0RC_1LE1RA_0LA0LF_1LG---_0LC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
