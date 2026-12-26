(* CTL7D_1359.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1359) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_00 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LD0LC_1RE0RA_1LF---_1RC0LF_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0RD0RC_1LE0LA_1RF---_1LC0RF_1LD1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_01 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LD1LB_0LE1RE_1RF1LC_0RA---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0RD1RB_0RE1LE_1LF1RC_0LA---_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_02 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LE1LD_1RE0LC_1LG1LF_---1LE_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0RE1RD_1LE0RC_1RG1RF_---1RE_0LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_03 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RE0LD_0LB0LF_0RA1RC_1LD0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LE0RD_0RB0RF_0LA1LC_1RD0RA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_04 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RF0LD_1RE0LC_0RA---_1LB1LE_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LF0RD_1LE0RC_0LA---_1RB1RE_1LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_05 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RF0LD_1RE0LC_0RA---_1LB1RA_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LF0RD_1LE0RC_0LA---_1RB1LA_1LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_06 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LD0LD_1RE0LC_1RF0RD_1LA0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RD0RD_1LE0RC_1LF0LD_1RA0LC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_07 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LE0LD_0LB1LF_0LF0LG_1RA---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RE0RD_0RB1RF_0RF0RG_1LA---_0LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_08 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF0LD_0RE1LC_1LC---_1RA0LB_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RF0RD_0LE1RC_1RC---_1LA0RB_1LD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_09 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LG0LD_1LE0LE_1RF0LD_1RA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RG0RD_1RE0RE_1LF0RD_1LA0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1359_10 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RD0LC_0RE0RF_0LE1LC_1RA0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LD0RC_0LE0LF_0RE1RC_1LA0LF_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_11 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RD0LD_0RE0LC_0LF---_1LA1RB_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LD0RD_0LE0RC_0RF---_1RA1LB_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_12 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RD0LD_0RE0LC_0LF---_1LA1RB_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LD0RD_0LE0RC_0RF---_1RA1LB_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_13 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RD1LD_1LE0LF_0RA0LC_0RF0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LD1RD_1RE0RF_0LA0RC_0LF0RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_14 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE0LD_1LC0LC_1LA0RF_1LF1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE0RD_1RC0RC_1RA0LF_1RF1LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_15 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE0LD_1LC0LC_1LA0RF_1RE---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE0RD_1RC0RC_1RA0LF_1LE---_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_16 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE0LD_1LC0LC_1LA0RF_1RE1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE0RD_1RC0RC_1RA0LF_1LE1LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_17 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE0LD_1LC0LC_1LA0RF_1RE1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE0RD_1RC0RC_1RA0LF_1LE1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_18 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE0LD_1LC0LC_1RA1RF_0LG---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE0RD_1RC0RC_1LA1LF_0RG---_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_19 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RF0LD_0RE0LC_0LB0LG_1LA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LF0RD_0LE0RC_0RB0RG_1RA0LC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_20 : ~halts (TM_from_str "1RB1RA_1LC1LA_0LG0LD_1RE1LF_0RD0RA_1LA0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_0RG0RD_1LE1RF_0LD0LA_1RA0RC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1359_21 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LD0LC_0RE1LB_1RC1RF_1RD0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1RD0RC_0LE1RB_1LC1LF_1LD0LG_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_22 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LE0LD_0LB1LG_1RF1RB_---0RE_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1RE0RD_0RB1RG_1LF1LB_---0LE_1LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1359_23 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LE0LD_1LC0RE_1RF0LG_1RB0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1RE0RD_1RC0LE_1LF0RG_1LB0LD_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1359_24 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LG1LD_1RE0RG_---0RF_1RB1LF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1RG1RD_1LE0LG_---0LF_1LB1RF_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
