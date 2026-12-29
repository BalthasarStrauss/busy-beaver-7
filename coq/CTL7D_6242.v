(* CTL7D_6242.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6242) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_00 : ~halts (TM_from_str "1RB---_0LC0RA_1LD1RD_0RB0LE_1LF1LA_0RE0LG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_1RD1LD_0LB0RE_1RF1RA_0LE0RG_0RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_01 : ~halts (TM_from_str "1RB---_0LC1RF_0LE1LD_0RD1RE_0LB0RG_1RG1RA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_0RE1RD_0LD1LE_0RB0LG_1LG1LA_1RB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_02 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LD0LE_0LF0RB_1LA1RA_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LG_1RD0RE_0RF0LB_1RA1LA_0LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_03 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RC_1RE0RA_1LF1RE_1LB1LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0LD1LC_1LE0LA_1RF1LE_1RB1RG_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_04 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RE_1LC1LA_0LD0RD_1LG0RB_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LE_1RC1RA_0RD0LD_1RG0LB_0RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_05 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RB_1LE1LF_0LE1RF_0RA1LC_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LB_1RE1RF_0RE1LF_0LA1RC_0LD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LC1LD_1RE0LB_1RF0RE_1RA1LB_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RC1RD_1LE0RB_1LF0LE_1LA1RB_0RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6242_07 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0LE1RA_0RC0LB_1LE0RD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LF0RD_0RE1LA_0LC0RB_1RE0LD_1LE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6242_08 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0LE1RA_0RC0LB_1LE0RD_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LF0RD_0RE1LA_0LC0RB_1RE0LD_1LE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_09 : ~halts (TM_from_str "1RB---_1LC1RA_0LC0LD_1RE1RD_0RB0LF_1LF0RG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0RC0RD_1LE1LD_0LB0RF_1RF0LG_0LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_10 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1LA_1LF1LE_0LC0RB_1LE0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RF1RA_1RF1RE_0RC0LB_1RE0LG_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_11 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1RA0RB_1RF1RA_0RD0LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RG0RD_1LA0LB_1LF1LA_0LD0RE_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RB_1LE0RE_0LF0RC_0LG0LA_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LB_1RE0LE_0RF0LC_0RG0RA_0LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6242_13 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LA0RG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_14 : ~halts (TM_from_str "1RB0LA_1LC1LG_---1LD_0RD0RE_1RF1RE_1LA1LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_---1RD_0LD0LE_1LF1LE_1RA1RG_1LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6242_15 : ~halts (TM_from_str "1RB0LB_1LC0RD_---1RA_1RE1RD_1LF1LB_0LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_---1LA_1LE1LD_1RF1RB_0RA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_16 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LD0RD_1RE0RD_1LA1RD_---0LG_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1RD0LD_1LE0LD_1RA1LD_---0RG_0RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_17 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LE_1LE0LF_0RB0LF_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RE_1RE0RF_0LB0RF_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_18 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RC0LF_1LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0LC0RF_1RA0RG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_19 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RG_0RE1LC_0RA1RF_1RE0LC_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0LG_0LE1RC_0LA1LF_1LE0RC_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_20 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LD_1LE0LG_1LF1LA_0RG---_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD0RD_1RE0RG_1RF1RA_0LG---_0LF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_21 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0RF_1RE0RG_1RB1RC_0LF1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0LF_1LE0LG_1LB1LC_0RF1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_22 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RG_0LE0LD_0RF1LA_0RB---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LG_0RE0RD_0LF1RA_0LB---_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6242_23 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LB1LD_0LE---_0RA1LB_0LD1RG_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RB1RD_0RE---_0LA1RB_0RD1LG_0RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6242_24 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_---1LE_1RF0LG_0LA1RA_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LC_1RA0LC_---1RE_1LF0RG_0RA1LA_1RB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
