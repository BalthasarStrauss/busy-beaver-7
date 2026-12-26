(* CTL7D_1558.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1558) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_00 : ~halts (TM_from_str "1RB1RD_1LC0LG_---1LD_0RE0LB_1RF0LE_1RA0RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_---1RD_0LE0RB_1LF0RE_1LA0LG_1RE0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_01 : ~halts (TM_from_str "1RB1RD_1LC0LG_---1RA_1RE0RE_1LF1RB_0RC0LB_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_---1LA_1LE0LE_1RF1LB_0LC0RB_1RE1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_02 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LD0LB_0RE0LF_1RF---_1RB0RA_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0RD0RB_0LE0RF_1LF---_1LB0LA_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_03 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LD0LB_0RE0LF_1RF---_1RB0RA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0RD0RB_0LE0RF_1LF---_1LB0LA_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_04 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LD1LB_1RE1RF_1LA---_1RG0RA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0RD1RB_1LE1LF_1RA---_1LG0LA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_05 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LD1LD_1LE0LC_0LF0RG_1RD---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0RD1RD_1RE0RC_0RF0LG_1LD---_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_06 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA0LB_1LE0RE_1RF1RE_0RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0LA0RB_1RE0LE_1LF1LE_0LA1RF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_07 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LD0LB_0RE0LC_---1RF_0RG0RC_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RD0RB_0LE0RC_---1LF_0LG0LC_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1558_08 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LD0LB_0RE0LF_---1RF_1RB0RA_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RD0RB_0LE0RF_---1LF_1LB0LA_1RB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_09 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LE0RA_1LE1RC_1RF1LB_---1LA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RE0LA_1RE1LC_1LF1RB_---1RA_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_10 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF1LD_0RE0RA_0LE0LC_1RC0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RF1RD_0LE0LA_0RE0RC_1LC0RB_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1558_11 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF1LD_0RE0RA_1LB0LC_1RC0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RF1RD_0LE0LA_1RB0RC_1LC0RB_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1558_12 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF1LD_0RE0RA_1LE0LC_1RC0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RF1RD_0LE0LA_1RE0RC_1LC0RB_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_13 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LG1RA_1LE0RC_0RB1LF_0LE1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RG1LA_1RE0LC_0LB1RF_0RE1RE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_14 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_0RE1RE_0RC0LF_0RD---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA0RB_0LE1LE_0LC0RF_0LD---_0RB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_15 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_1LE1RB_---0RF_1LD0RC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA0RB_1RE1LB_---0LF_1RD0LC_1LB0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_16 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA1LB_1RF0LE_---0RF_1RA0LB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA1RB_1LF0RE_---0LF_1LA0RB_1RE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_17 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA1LB_1RF1RE_0RG0RD_1LA---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA1RB_1LF1LE_0LG0LD_1RA---_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_18 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA1LB_1RF1RE_0RG0RD_1RE---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA1RB_1LF1LE_0LG0LD_1LE---_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_19 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0LB_1LE1RB_0RA0LF_1LG---_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD0RB_1RE1LB_0LA0RF_1RG---_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_20 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0RD_1RE1LB_0RF1LG_---1RB_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD0LD_1LE1RB_0LF1RG_---1LB_1RB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_21 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0RD_1RE1LB_0RF1LG_---1RB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD0LD_1LE1RB_0LF1RG_---1LB_1LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_22 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0RD_1RE1LB_1RF1LG_---0LB_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD0LD_1LE1RB_1LF1RG_---0RB_1RB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_23 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0RD_1RE1LB_1RF1LG_---0LB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD0LD_1LE1RB_1LF1RG_---0RB_1LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1558_24 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1LB_0RE0LF_1LA0RB_---1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD1RB_0LE0RF_1RA0LB_---1RG_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
