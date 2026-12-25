(* CTL7D_296.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 296) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_00 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0RE_1LE1RA_1RG0LF_1LE0LE_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1LD0LE_1RE1LA_1LG0RF_1RE0RE_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_01 : ~halts (TM_from_str "1RB---_0LB1LC_0LD1LC_1RE0LE_0RF1LG_0LG1RE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_0RD1RC_1LE0RE_0LF1RG_0RG1LE_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_02 : ~halts (TM_from_str "1RB---_0LB1RC_0RD1RG_1RE1RC_1LF1LE_1LA0LE_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_0LD1LG_1LE1LC_1RF1RE_1RA0RE_0LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_296_03 : ~halts (TM_from_str "1RB---_0LC0LA_1LD1LB_0RE1LC_0RF1RF_1RG0RE_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RA_1RD1RB_0LE1RC_0LF1LF_1LG0LE_1RC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_04 : ~halts (TM_from_str "1RB---_0LC0LG_1RC1RD_1RE0LB_1RF0RA_1LD0RD_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1LC1LD_1LE0RB_1LF0LA_1RD0LD_0LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_05 : ~halts (TM_from_str "1RB---_0LC0RB_0RF1LD_0RE0LF_1LB1RA_0LG1LB_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_0LF1RD_0LE0RF_1RB1LA_0RG1RB_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_06 : ~halts (TM_from_str "1RB---_0LC0RC_1RD0LD_0RE0LF_1LB0RC_1LG1LA_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LD0RD_0LE0RF_1RB0LC_1RG1RA_0LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_07 : ~halts (TM_from_str "1RB---_0LC0RC_1RF1RD_1RE0LG_1RC0RD_1LD1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LF1LD_1LE0RG_1LC0LD_1RD1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_08 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_1RB0LG_0RA1RF_1RG0RD_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD1RC_1LB0RG_0LA1LF_1LG0LD_0RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_09 : ~halts (TM_from_str "1RB---_0LC0RE_1LG1LD_1RE0LE_0RA0RF_1LC1RF_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RG1RD_1LE0RE_0LA0LF_1RC1LF_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_10 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0RD_1LC0LG_0LF0LC_1RG0RD_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RE0LD_1RC0RG_0RF0RC_1LG0LD_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_11 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1LE0LF_1RF0LD_1RA0RG_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1RE0RF_1LF0RD_1LA0LG_1LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_12 : ~halts (TM_from_str "1RB---_0LC1LC_1RD1LB_0RE1LF_1LA0RB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD1RB_0LE1RF_1RA0LB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_13 : ~halts (TM_from_str "1RB---_0LC1RE_1LC0LD_1RE1LD_0RF1RB_0RG1LB_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RC0RD_1LE1RD_0LF1LB_0LG1RB_1RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_14 : ~halts (TM_from_str "1RB---_0LC1RG_1RF1LD_0LE0LD_1RC1LE_0RB0RA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LF1RD_0RE0RD_1LC1RE_0LB0LA_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_296_15 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0RB_1LE1LB_0LF1LE_1LG0LD_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1LD0LB_1RE1RB_0RF1RE_1RG0RD_0LB1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_16 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RG_1LD0LE_0LA1RF_1RF0LG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LG_1RD0RE_0RA1LF_1LF0RG_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_17 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LC_1LE0LB_1RF1LC_0RA0RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RC_1RE0RB_1LF1RC_0LA0LG_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_18 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_1RE0LG_1RF1LE_1RG0LD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_1LE0RG_1LF1RE_1LG0RD_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_19 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_0RB0RG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_0LB0LG_1RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_20 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RE_1LE0RB_1LF0LD_0RF0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LE_1RE0LB_1RF0RD_0LF0RG_1RC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_21 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_0LE0RG_0LB1LE_1LC0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RC_0RE0LG_0RB1RE_1RC0LD_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_22 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LE0LF_1LD0LF_0LA1RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RE0RF_1RD0RF_0RA1LA_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_296_23 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RA_0RE0LG_1RF0LD_1RC0LF_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LA_0LE0RG_1LF0RD_1LC0RF_0RD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_24 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RF_0LE0LD_1RE0LC_1LA0LG_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LF_0RE0RD_1LE0RC_1RA0RG_1LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
