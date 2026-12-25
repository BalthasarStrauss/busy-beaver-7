(* CTL7D_215.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 215) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_00 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_0RE1LF_1LC1RA_1LG0LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_0LE1RF_1RC1LA_1RG0RC_1LB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_01 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RA_0LE0RC_0LG0LF_1LD1LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LA_0RE0LC_0RG0RF_1RD1RG_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_02 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RB_0LE0RF_1RF1LE_1RA1LB_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LB_0RE0LF_1LF1RE_1LA1RB_0RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_215_03 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RB_0LE1LF_0LA1LD_1LD0LC_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LB_0RE1RF_0RA1RD_1RD0RC_0RF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_04 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RD_1LE0RF_0LG1LD_0LG1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LD_1RE0LF_0RG1RD_0RG1RE_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_05 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RD_1LE1RB_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LD_1RE1LB_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_06 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RD_1LE1RB_1LF0LE_1LC1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LD_1RE1LB_1RF0RE_1RC1RF_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_07 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RD_1LE1RB_1LF0LE_1LC1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LD_1RE1LB_1RF0RE_1RC1RF_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_08 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LE_0LE0RE_1LF1LE_0LG0LD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RE_0RE0LE_1RF1RE_0RG0RD_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_09 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RE_0LE0RE_1LF1LE_0LG0LD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LE_0RE0LE_1RF1RE_0RG0RD_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_215_10 : ~halts (TM_from_str "1RB---_1RC1LB_0LD1RF_1RA0LE_1LC0RE_0RG1RC_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0RD1LF_1LA0RE_1RC0LE_0LG1LC_0LD1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_11 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0LG_1RE1RA_1LF0RG_1RD1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD0RG_1LE1LA_1RF0LG_1LD1RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_12 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RB_1LE1RA_0LF1LG_1LA0LE_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LB_1RE1LA_0RF1RG_1RA0RE_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_13 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RF_1LE1RD_1LF1LC_0RA0LG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LF_1RE1LD_1RF1RC_0LA0RG_0RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_14 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RF_1RE0RA_1LF0LG_1RC0LE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LF_1LE0LA_1RF0RG_1LC0RE_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_15 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RC_1LE1RD_0LB1LF_1LG1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD1LC_1RE1LD_0RB1RF_1RG1RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_16 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RE_1LA1RF_1RA0LE_1RC1RG_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD1LE_1RA1LF_1LA0RE_1LC1LG_1RB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_215_17 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RG_0RE0LF_1RF0LF_1LE0LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD1LG_0LE0RF_1LF0RF_1RE0RB_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_215_18 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RG_0RE1LD_1RF0LF_1LE0LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD1LG_0LE1RD_1LF0RF_1RE0RB_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_19 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RD_0RB0LE_1LF1LA_1LG0LC_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LD_0LB0RE_1RF1RA_1RG0RC_1RC1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_20 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_0LA0LE_1RF0LB_1LC0RF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LG_0RA0RE_1LF0RB_1RC0LF_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_21 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_0LF0LE_0LC1LD_1LB0LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LG_0RF0RE_0RC1RD_1RB0RA_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_22 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RE_0RA0LE_0RG1LF_0LD0LC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD1LE_0LA0RE_0LG1RF_0RD0RC_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_23 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RF_0RE0LF_1LA1RA_1RC1LG_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LF_0LE0RF_1RA1LA_1LC1RG_0RF0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_215_24 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RF_1RE0LD_0LB0RE_1RA0RG_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LF_1LE0RD_0RB0LE_1LA0LG_1RG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
