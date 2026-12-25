(* CTL7D_192.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 192) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_00 : ~halts (TM_from_str "1RB---_1LC0RA_1LF0LD_1RE1RF_1RD1RC_1LG0LB_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RF0RD_1LE1LF_1LD1LC_1RG0RB_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_192_01 : ~halts (TM_from_str "1RB---_1LC0RA_1RE0LD_0LB0LC_1LF0RF_1RG1LC_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LE0RD_0RB0RC_1RF0LF_1LG1RC_0LE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_02 : ~halts (TM_from_str "1RB---_1LC0RA_1RE0RD_0LG0RB_1LF0RC_1LG0LD_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LE0LD_0RG0LB_1RF0LC_1RG0RD_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_03 : ~halts (TM_from_str "1RB---_1LC0RB_0LD0RD_1RF0LE_1RD1LD_1RC1RG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RD0LD_1LF0RE_1LD1RD_1LC1LG_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_04 : ~halts (TM_from_str "1RB---_1LC0RB_0RG1LD_0LE1LD_0LF0LD_1LA1RD_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LG1RD_0RE1RD_0RF0RD_1RA1LD_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_05 : ~halts (TM_from_str "1RB---_1LC0RB_1LD0RB_1RE1RD_1LF0LF_1RG0LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD0LB_1LE1LD_1RF0RF_1LG0RE_0LA0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LD_1LE1RF_0LF0LD_0RG0LG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LD0RD_1RE1LF_0RF0RD_0LG0RG_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LD_1LE1RF_0LF0RF_0RG0LG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LD0RD_1RE1LF_0RF0LF_0LG0RG_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_08 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0RD_1RA1LC_0LD0LF_1LE1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LE0LD_1LA1RC_0RD0RF_1RE1LG_0LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_09 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0RD_1RA1LE_1LC0RE_1RD0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LF0LD_1LA1RE_1RC0LE_1LD0RG_0RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_10 : ~halts (TM_from_str "1RB---_1LC0RC_1LB1LD_0LE0LG_1RE0RF_0RB1RD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RB1RD_0RE0RG_1LE0LF_0LB1LD_1RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_11 : ~halts (TM_from_str "1RB---_1LC0RC_1LD1LB_1LE0LC_1RE0RF_1RA0RG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RD1RB_1RE0RC_1LE0LF_1LA0LG_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_12 : ~halts (TM_from_str "1RB---_1LC0RC_1LF0RD_0LG0RE_1LC1LA_0LD1LE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RF0LD_0RG0LE_1RC1RA_0RD1RE_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_192_13 : ~halts (TM_from_str "1RB---_1LC0RC_1RB0RD_1LE1RE_1LF0LB_0LG0LD_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LB0LD_1RE1LE_1RF0RB_0RG0RD_0RB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RB1RD_0RB1RE_1LF0RC_1LA0LG_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LB1LD_0LB1LE_1RF0LC_1RA0RG_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_15 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE0LD_0RE0LB_1LD0RG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_1RE0RD_0LE0RB_1RD0LG_1LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_16 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1RE0LC_1RC0RG_1LG1RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_1LE0RC_1LC0LG_1RG1LD_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_17 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_1RE0LC_1RF0LF_1LC1RD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LG0RD_1LE0RC_1LF0RF_1RC1LD_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_18 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LB_0RE0LF_1RF0RF_1LG0RA_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD0RB_0LE0RF_1LF0LF_1RG0LA_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_19 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LC_0RE0LB_1RF1RA_0RG0RD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD0RC_0LE0RB_1LF1LA_0LG0LD_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_20 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LC_0RE0LB_1RF1RA_0RG0RD_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD0RC_0LE0RB_1LF1LA_0LG0LD_1LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_21 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LC_0RE0LB_1RF1RG_0RG0RD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD0RC_0LE0RB_1LF1LG_0LG0LD_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_192_22 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LC_1RC1LE_1RF1LD_1RA0RG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD0RC_1LC1RE_1LF1RD_1LA0LG_1LG0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_23 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1RD_1RF1RE_1LF0RB_1LG0LC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1LD_1LF1LE_1RF0LB_1RG0RC_0RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_192_24 : ~halts (TM_from_str "1RB---_1LC0RD_0LG0LD_0RE1LF_0LF1RE_1LB0RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RG0RD_0LE1RF_0RF1LE_1RB0LG_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
