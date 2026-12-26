(* CTL7D_1887.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1887) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_00 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LF_1RE0LA_0LB1RF_1LA1RG_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RF_1LE0RA_0RB1LF_1RA1LG_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_01 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0LE0LD_1RE0RF_1LA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0RE0RD_1LE0LF_1RA1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_02 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_1LA0LD_1LA1RE_0LA0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RA0RD_1RA1LE_0RA0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1887_03 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD0LC_1RB1RE_1LC---_1RG0LA_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD0RC_1LB1LE_1RC---_1LG0RA_0RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_04 : ~halts (TM_from_str "1RB1LC_0LA1LC_0LD0RD_1RE0LE_1RF1LG_1LB0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RC_0RD0LD_1LE0RE_1LF1RG_1RB0RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_05 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0RF_1LB1RE_0RC0RD_1RG1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0LF_1RB1LE_0LC0LD_1LG1RB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1887_06 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD0LB_1RE0RC_1LC1LF_1LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD0RB_1LE0LC_1RC1RF_1RG0LA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1RE_0LF1RF_0RB1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1LE_0RF1LF_0LB1RD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RE_0LF1RE_0RB1LB_0RG1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LE_0RF1LE_0LB1RB_0LG1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_09 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1LD_0LE1LC_0RF0LA_1LB1RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_1RE1RD_0RE1RC_0LF0RA_1RB1LG_0LE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_10 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LA0LD_1LC1LF_0RD1RE_1LG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RE_1RA0RD_1RC1RF_0LD1LE_1RG0LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_11 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1LE_0LA1RF_0RG0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1RE_0RA1LF_0LG0LE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_12 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LG1LD_0RB---_1RF0RA_1LA1LC_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RG1RD_0LB---_1LF0LA_1RA1RC_1RF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_13 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LF0LD_1LE0RG_1LF1LD_0RA1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_0RF0RD_1RE0LG_1RF1RD_0LA1RA_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_14 : ~halts (TM_from_str "1RB1LC_0LC1RF_1LA0LD_1RE1LA_0LD---_0RG0RD_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1RA0RD_1LE1RA_0RD---_0LG0LD_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1887_15 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1RD_0RB0LD_1LF0RC_0RA1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LE1LD_0LB0RD_1RF0LC_0LA1LG_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_16 : ~halts (TM_from_str "1RB1LC_0RC0RE_0RD0LD_1LA0LG_0RF1RA_1LF0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0LD0RD_1RA0RG_0LF1LA_1RF0RA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_17 : ~halts (TM_from_str "1RB1LC_1LA0LA_1RD1RE_1RE0RC_1RB0LF_---1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RA_1LD1LE_1LE0LC_1LB0RF_---1RG_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_18 : ~halts (TM_from_str "1RB1LC_1LA0LD_0RB1LD_0LE0RE_1RF0LF_1RB1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_0LB1RD_0RE0LE_1LF0RF_1LB1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_19 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LF_1RG0RB_1RA0RC_1LC0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RF_1LG0LB_1LA0LC_1RC0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_20 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0LB_0LE0LD_1RE0RF_1RF0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0RB_0RE0RD_1LE0LF_1LF0RC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_21 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_1RB0RE_1RG1RF_1RC0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RF_1LB0LE_1LG1LF_1LC0RC_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_22 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0LG_1RF1LE_---0RD_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0RG_1LF1RE_---0LD_0RG1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_23 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RC0LD_1RA1LE_0LA0LF_1RC1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LC0RD_1LA1RE_0RA0RF_1LC1RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1887_24 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1LC1RB_1RF0RA_1LG0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1RC1LB_1LF0LA_1RG0RC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
