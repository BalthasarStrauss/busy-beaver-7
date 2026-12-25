(* CTL7D_198.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 198) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_00 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_1RF0LB_0LA1LB_1RD0RG_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_1LF0RB_0RA1RB_1LD0LG_0RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_01 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_1RF0LB_0LA1LB_1RG0RG_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_1LF0RB_0RA1RB_1LG0LG_0RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_02 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LB_0RF1RE_0RC0LG_1RA0LF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD0RB_0LF1LE_0LC0RG_1LA0RF_0LB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_03 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LB_0RF1RE_0RC0LG_1RA0RA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD0RB_0LF1LE_0LC0RG_1LA0LA_0LB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_04 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LD_1RA0LC_0LF1RF_0RC0RG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD0RD_1LA0RC_0RF1LF_0LC0LG_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_198_05 : ~halts (TM_from_str "1RB---_1LC1LE_1RF0LD_1RA1LB_0LC0LB_1RG0RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LF0RD_1LA1RB_0RC0RB_1LG0LC_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_198_06 : ~halts (TM_from_str "1RB---_1LC1LE_1RF1LD_1LE0RB_0LC1LB_0RG0LB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LF1RD_1RE0LB_0RC1RB_0LG0RB_0LA1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_198_07 : ~halts (TM_from_str "1RB---_1LC1LE_1RF1LD_1RE0RB_0LC1LB_0RG0LB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LF1RD_1LE0LB_0RC1RB_0LG0RB_0LA1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_08 : ~halts (TM_from_str "1RB---_1LC1LE_1RG0RD_0RB0LE_0LF1RD_1LC1LB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LG0LD_0LB0RE_0RF1LD_1RC1RB_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_09 : ~halts (TM_from_str "1RB---_1LC1LF_0LA1RD_1LC1RE_1LF0RC_0LD1LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RA1LD_1RC1LE_1RF0LC_0RD1RG_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_10 : ~halts (TM_from_str "1RB---_1LC1LF_0LD0LC_1RD0RE_1LB1RE_0LG1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RD0RC_1LD0LE_1RB1LE_0RG1RG_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_11 : ~halts (TM_from_str "1RB---_1LC1LF_0RD0LB_1RG1RE_1RC1RE_0RG1LB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0LD0RB_1LG1LE_1LC1LE_0LG1RB_1LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_12 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LB_0LE1LD_0RA0LG_0RG1RF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RB_0RE1RD_0LA0RG_0LG1LF_0LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_13 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_0LE1LD_0RA0LG_0RG1RF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_0RE1RD_0LA0RG_0LG1LF_0LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_14 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1RG0RE_1RC0RB_0LC1LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_1LG0LE_1LC0LB_0RC1RE_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_15 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1RG0RE_1RC0RB_0LC1LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_1LG0LE_1LC0LB_0RC1RE_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_16 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_0LC0RC_0LB1RG_1LB1LC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LE0RD_0RC0LC_0RB1LG_1RB1RC_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_17 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0LB_1RE0RF_1RD1RA_0LC1RF_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RD0RB_1LE0LF_1LD1LA_0RC1LF_0RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_18 : ~halts (TM_from_str "1RB---_1LC1LG_0LE1LD_1RE0LD_1RG0LF_0RA0LC_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RE1RD_1LE0RD_1LG0RF_0LA0RC_1LE0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_19 : ~halts (TM_from_str "1RB---_1LC1LG_0LF1RD_0RC0LE_0LB1LE_1RA0RD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RF1LD_0LC0RE_0RB1RE_1LA0LD_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_20 : ~halts (TM_from_str "1RB---_1LC1LG_0LF1RD_0RE0LD_1LB0RC_0RG1LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RF1LD_0LE0RD_1RB0LC_0LG1RA_1LE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_21 : ~halts (TM_from_str "1RB---_1LC1LG_0RD0LB_1LE1RC_1RF1RA_1LC0RE_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0LD0RB_1RE1LC_1LF1LA_1RC0LE_0RC0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_22 : ~halts (TM_from_str "1RB---_1LC1LG_1RE0LD_0LB1LE_1LD0RF_0RC0RG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LE0RD_0RB1RE_1RD0LF_0LC0LG_0RA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_198_23 : ~halts (TM_from_str "1RB---_1LC1LG_1RE1LD_1LB0LF_0RD1RE_0LG1LC_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LE1RD_1RB0RF_0LD1LE_0RG1RC_1RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_24 : ~halts (TM_from_str "1RB---_1LC1RA_1LE1RD_1RG0RC_0LF1LF_0LD0LE_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1RE1LD_1LG0LC_0RF1RF_0RD0RE_1LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
