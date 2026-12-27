(* CTL7D_2974.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2974) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2974_00 : ~halts (TM_from_str "1RB1LC_0RC0LA_1LD0RF_0LE1LG_1RA0LB_0LA1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RA_1RD0LF_0RE1RG_1LA0RB_0RA1LE_0RA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_01 : ~halts (TM_from_str "1RB1LC_0RC0LA_1LD1RE_1LB1LG_1RA0LF_0RE0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RA_1RD1LE_1RB1RG_1LA0RF_0LE0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_02 : ~halts (TM_from_str "1RB1LC_0RC0RA_0LD0RA_1LA1LE_0LF---_0RC0LG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LA_0RD0LA_1RA1RE_0RF---_0LC0RG_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_03 : ~halts (TM_from_str "1RB1LC_0RC0RA_0RD0LF_1RE1RA_1LA1RB_1LG---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LA_0LD0RF_1LE1LA_1RA1LB_1RG---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_04 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LA_1LE0RF_1LF1RE_1RG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA0RA_1RE0LF_1RF1LE_1LG0RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LA_1LE1LA_1LF1RA_1RF0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0RA_1RE1RA_1RF1LA_1LF0LG_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_06 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LA_1LE1LA_1LF1RA_1RG0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0RA_1RE1RA_1RF1LA_1LG0LD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2974_07 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LD0RE_0LE0RC_0LF1LD_1RG1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_0RD0LE_0RE0LC_0RF1RD_1LG1RG_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_08 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LF_1RE1RA_1RC1RD_0LA1RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RF_1LE1LA_1LC1LD_0RA1LF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_09 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_0RE1LG_1RB1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_0LE1RG_1LB1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_10 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LG_0RF0RE_1RD0LC_0LA0RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RG_0LF0LE_1LD0RC_0RA0LA_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_11 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LA0RB_0LA1RE_1RF---_0RG0LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RA0LB_0RA1LE_1LF---_0LG0RG_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2974_12 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD1LG_0LF0RE_1RA0LC_0LA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD1RG_0RF0LE_1LA0RC_0RA0RD_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_13 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LG_1RE1RB_1LF---_1LA0LF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RG_1LE1LB_1RF---_1RA0RF_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1LF_1LA0LD_1LA1RE_0LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1RF_1RA0RD_1RA1LE_0RG0RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2974_15 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_1LE0LD_1RB1LG_0RE0RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_1RE0RD_1LB1RG_0LE0LG_1LD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_16 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LF_1RE0LD_1LF1RE_1LE1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RF_1LE0RD_1RF1LE_1RE1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_17 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LE_0RE---_1LF0LA_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD1RE_0LE---_1RF0RA_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2974_18 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD0LA_0RE0RE_1LB0RF_0RG1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RD0RA_0LE0LE_1RB0LF_0LG1RF_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2974_19 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD0LA_0RE0RE_1LB0RF_1RG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RD0RA_0LE0LE_1RB0LF_1LG1RA_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_20 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LC_0RF1RE_1RC0RE_1RA1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RC_0LF1LE_1LC0LE_1LA1LG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_21 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_1LA0RG_1RF1RD_---0RD_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_1RA0LG_1LF1LD_---0LD_1RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_22 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1RG_1LA1LD_1RA0RF_1RC0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD1LG_1RA1RD_1LA0LF_1LC0LD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_23 : ~halts (TM_from_str "1RB1LC_1LB0RA_1RD0RF_1RG1LE_---0LF_1RD0LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0LA_1LD0LF_1LG1RE_---0RF_1LD0RD_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2974_24 : ~halts (TM_from_str "1RB1LC_1LC0LB_1LD1LA_1LE0LF_0RF0RA_1LG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_1RD1RA_1RE0RF_0LF0LA_1RG1LF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
