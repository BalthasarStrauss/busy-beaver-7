(* CTL7D_2800.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2800) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_00 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1LD_1LE0RB_1RF0LB_1RB0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1RD_1RE0LB_1LF0RB_1LB0LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_01 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1RD_1LE1LD_1RF0LB_1RG0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1LD_1RE1RD_1LF0RB_1LG0LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_02 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_0RE1LF_1LA1RE_1LG0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_0LE1RF_1RA1LE_1RG0RB_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_03 : ~halts (TM_from_str "1RB1RB_1LC1RB_---1LD_1LE1LG_0LF0LE_1RF0RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LB_---1RD_1RE1RG_0RF0RE_1LF0LA_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2800_04 : ~halts (TM_from_str "1RB1RB_1RC---_1LD0RA_0RF1RE_1LC0LE_0RC1RG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_1RD0LA_0LF1LE_1RC0RE_0LC1LG_0LE1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2800_05 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD0RG_1RE1RB_1LF1LB_0RF1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_1LD0LG_1LE1LB_1RF1RB_0LF1RA_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_06 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LA0RD_1LE0LG_1RB0LF_1RA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_1RA0LD_1RE0RG_1LB0RF_1LA0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_07 : ~halts (TM_from_str "1RB1RC_0LA1RF_0RD0RE_1LE0RG_1LA0LD_---1RB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LF_0LD0LE_1RE0LG_1RA0RD_---1LB_1RD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_08 : ~halts (TM_from_str "1RB1RC_0LC---_1RF0RD_1RE0LF_0LA0RA_0LG1LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LF0LD_1LE0RF_0RA0LA_0RG1RG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_09 : ~halts (TM_from_str "1RB1RC_0RC0LA_1RD1RA_1LE0LG_0RB1LF_1RC1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RA_1LD1LA_1RE0RG_0LB1RF_1LC1RD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2800_10 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RF_0LE0LF_0RF1LD_1RA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD0LF_0RE0RF_0LF1RD_1LA0RD_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2800_11 : ~halts (TM_from_str "1RB1RC_1LA---_1LE0LD_1RG1LC_1RF1LD_1LE1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1RE0RD_1LG1RC_1LF1RD_1RE1LG_1LA0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_12 : ~halts (TM_from_str "1RB1RC_1LA0LD_1LD1RC_---1LE_1LF1LB_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_1RD1LC_---1RE_1RF1RB_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_13 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_1RE1LC_1RB1LF_---0LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_1LE1RC_1LB1RF_---0RG_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_14 : ~halts (TM_from_str "1RB1RC_1LA0RG_---1RD_0RE1RF_1LB0LE_1LE0RB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_---1LD_0LE1LF_1RB0RE_1RE0LB_1RD0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_15 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_0LE1LE_1LF0RG_0LA0LD_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_0RE1RE_1RF0LG_0RA0RD_0RG1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_16 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_1LE1LC_1RE0LF_0RD0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_1RE1RC_1LE0RF_0LD0RG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_17 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RB0LD_0LB0LC_0RE1RF_0RG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1LB0RD_0RB0RC_0LE1LF_0LG---_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_18 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LE0LD_1LC0RE_1RA1LC_0RD1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RE0RD_1RC0LE_1LA1RC_0LD1LG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_19 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB1RE_0LA1LD_0RF1RG_---1RA_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB1LE_0RA1RD_0LF1LG_---1LA_0LE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_20 : ~halts (TM_from_str "1RB1RC_1RC0LF_1RD1LC_1LE0RA_0LB1LE_1RD1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1LD1RC_1RE0LA_0RB1RE_1LD1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_21 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RB_1RE1LE_0LA0LD_1RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LB_1LE1RE_0RA0RD_1LG1LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_22 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LD0RF_1LE0LD_1LB1RG_0RA0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RD0LF_1RE0RD_1RB1LG_0LA0LE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_23 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RA0LE_1RB0LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LA0RE_1LB0RD_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2800_24 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0LF_1LA1LE_0RA0LD_---1LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD0RF_1RA1RE_0LA0RD_---1RG_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
