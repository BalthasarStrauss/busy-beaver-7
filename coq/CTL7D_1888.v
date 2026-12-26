(* CTL7D_1888.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1888) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_00 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD1LE_1RA1LD_0LF0LA_0RA---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD1RE_1LA1RD_0RF0RA_0LA---_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1888_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RD1LF_1LE1RE_1RF0RC_1RG0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1LD1RF_1RE1LE_1LF0LC_1LG0RA_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_02 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_0RG0LD_1RB1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_0LG0RD_1LB1LD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_1LF0RE_1RF1RB_---1RG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_1RF0LE_1LF1LB_---1LG_1RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_04 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_1RB0RE_1RF1RB_---1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_1LB0LE_1LF1LB_---1LG_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_05 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB1LE_1RE1RB_---0RF_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB1RE_1LE1LB_---0LF_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_06 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LE_1RE0LB_1LC0RF_1RG---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RE_1LE0RB_1RC0LF_1LG---_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_07 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_0RE0LF_---0LF_1RG0LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_0LE0RF_---0RF_1LG0RB_1LB0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1888_08 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LA_1LA1LE_1LD1RB_0RG0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RA_1RA1RE_1RD1LB_0LG0LE_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_09 : ~halts (TM_from_str "1RB1LC_1LC0LF_0LC1RD_0RG1RE_1LB1RC_0LA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_0RC1LD_0LG1LE_1RB1LC_0RA1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_10 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_0RB1RA_1RF0LF_1RB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_0LB1LA_1LF0RF_1LB0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_11 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_1RB1LG_0LF0RF_1RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_1LB1RG_0RF0LF_1LB1RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_12 : ~halts (TM_from_str "1RB1LC_1LC0RF_---1LD_0LE0LG_1LA0LE_1LA1RF_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_---1RD_0RE0RG_1RA0RE_1RA1LF_1LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1888_13 : ~halts (TM_from_str "1RB1LC_1LC1LG_---1RD_0RE1RE_1LF1RD_0LA1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_---1LD_0LE1LE_1RF1LD_0RA1RB_0RD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_14 : ~halts (TM_from_str "1RB1LC_1LC1RA_---0LD_1LE0LG_1RF1LE_1LG0RE_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LA_---0RD_1RE0RG_1LF1RE_1RG0LE_0LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_15 : ~halts (TM_from_str "1RB1LC_1RC0LB_1LD1RE_1RB0LA_1LF1RG_---0RD_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RB_1RD1LE_1LB0RA_1RF1LG_---0LD_0LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_16 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD0RB_1RA1LE_0LG1LF_0LC0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD0LB_1LA1RE_0RG1RF_0RC0RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_17 : ~halts (TM_from_str "1RB1LC_1RC0RC_1LA0LD_1RE0LC_1RF---_1RA0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LC_1RA0RD_1LE0RC_1LF---_1LA0LG_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1888_18 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0RE_0LB1LE_1RF0LD_1RG0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1RD0LE_0RB1RE_1LF0RD_1LG0LC_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_19 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0LG_0LE0LD_1RE0RB_1RA0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0RG_0RE0RD_1LE0LB_1LA0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_20 : ~halts (TM_from_str "1RB1LD_0LB1LC_0RA1LC_1RE0LE_0RG1LF_---0LD_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1RC_0LA1RC_1LE0RE_0LG1RF_---0RD_1RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_21 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0LB0LE_1LG0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0RB0RE_1RG0RA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_22 : ~halts (TM_from_str "1RB1LD_0LC0RF_---1LD_0LE1LG_1LA0LE_1LA1RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---1RD_0RE1RG_1RA0RE_1RA1LF_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_23 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_1RA1LE_0LA1LE_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_1LA1RE_0RA1RE_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1888_24 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0LE_0LA0LG_1LE1LF_1LG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0RE_0RA0RG_1RE1RF_1RG---_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
