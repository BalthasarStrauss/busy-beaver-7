(* CTL7D_4471.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4471) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_00 : ~halts (TM_from_str "1RB---_0LC1RC_0RD1RD_1LE1RB_1LA0LF_1LG1LF_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_0LD1LD_1RE1LB_1RA0RF_1RG1RF_1RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_01 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RG_1LD0LE_1LF1LA_0LA1LE_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD0LG_1RD0RE_1RF1RA_0RA1RE_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_02 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RG_1LD0LE_1LF1LD_0LA1LE_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD1LG_1RD0RE_1RF1RD_0RA1RE_0LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_03 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_0RB0LE_0LE1LF_1LA0LF_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_0LB0RE_0RE1RF_1RA0RF_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_04 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_0RD0RB_0RG1LF_1RG0LF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_0LD0LB_0LG1RF_1LG0RF_1RE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_05 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LD_1LE0RB_1LB0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0RD_1RE0LB_1RB0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_06 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1LD_1LE0RB_0LB0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1RD_1RE0LB_0RB0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_07 : ~halts (TM_from_str "1RB---_1LC1RD_1LE1LA_1LG0LE_1LA0RF_0RD0LC_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE1RA_1RG0RE_1RA0LF_0LD0RC_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LG1LE_0LA0LE_0RF1RC_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1RG1RE_0RA0RE_0LF1LC_0LB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LC0RD_1RG1LE_0LE1LF_0LA0LF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RC0LD_1LG1RE_0RE1RF_0RA0RF_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1RD0LE_1LC0RA_1LA1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_1LD0RE_1RC0LA_1RA1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_11 : ~halts (TM_from_str "1RB0LA_0LC0LE_1RF0RD_1LE---_1LC1LA_1LE0RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_1LF0LD_1RE---_1RC1RA_1RE0LG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4471_12 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_0LC---_1LA0RB_1LE0RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_0RC---_1RA0LB_1RE0LG_1RE0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4471_13 : ~halts (TM_from_str "1RB0LA_1LC0LC_1RD0LB_---0RE_0RE0RF_1LG1LA_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_1LD0RB_---0LE_0LE0LF_1RG1RA_0RG1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_14 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RF1RD_0LE0RD_0LB1LG_1LF1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LF1LD_0RE0LD_0RB1RG_1RF1LC_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_15 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD---_0RD1RE_1LB0LA_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD---_0LD1LE_1RB0RA_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_16 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LC1LD_0LG1RE_0RE0RF_1RG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0RC1RD_0RG1LE_0LE0LF_1LG---_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_17 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0LD1LE_0LA0LE_1RG---_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LF_0RD1RE_0RA0RE_1LG---_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_18 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_1RE1LB_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_1LE1RB_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_19 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1RA_0RE0LD_0RF1LG_1LB1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1LA_0LE0RD_0LF1RG_1RB1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_20 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LA0RD_1RE1LD_---1RC_0LG1LF_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RC_1RA0LD_1LE1RD_---1LC_0RG1RF_1LG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_21 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD0RE_0LE1LD_0RA1LF_1RA0RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD0LE_0RE1RD_0LA1RF_1LA0LF_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_22 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1LB1LF_1LC1RA_1LG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1RB1RF_1RC1LA_1RG---_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_23 : ~halts (TM_from_str "1RB0RA_1LB0RC_0RA0LD_1LE0LF_0RF1LB_1RC1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0LC_0LA0RD_1RE0RF_0LF1RB_1LC1RG_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4471_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_0LE0LC_0RC1LF_1LG0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LB0RD_0RE0RC_0LC1RF_1RG0RF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
