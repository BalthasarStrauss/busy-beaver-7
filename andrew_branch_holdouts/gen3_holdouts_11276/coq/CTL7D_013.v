(* CTL7D_013.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 13) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_00 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_01 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_02 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_03 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_05 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_06 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_07 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_08 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_09 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_10 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_11 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_12 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_13 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_14 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_15 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0RG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_16 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0LG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_17 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_18 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0LG_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_19 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0LG_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_20 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_21 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0LG_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_22 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0LG_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_013_23 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0LG_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_013_24 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD1LC_1RD1RA_1LF1LB_0LD0LG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
