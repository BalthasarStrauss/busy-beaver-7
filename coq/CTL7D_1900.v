(* CTL7D_1900.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1900) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE0RB_1RA0RG_0RE---_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE0LB_1LA0LG_0LE---_0RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE0RB_1RA0RG_0RE---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE0LB_1LA0LG_0LE---_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA0LA_0RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA0RA_0LB1LG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_03 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA0LC_0RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA0RC_0LG0RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA0LD_0RG0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA0RD_0LG0RB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA0LG_0RE0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA0RG_0LE0RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA0LG_0RE1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA0RG_0LE1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA0RG_0RE1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA0LG_0LE1LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA1LG_0RB0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA1RG_0LB0RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA1LG_0RB1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA1RG_0LB1LA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA1LG_0RE0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA1RG_0LE0RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA1RB_0RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA1LB_0LB1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD1LB_---0RA_0RB1RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD1RB_---0LA_0LB1LG_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LD_1RE1LG_0RA---_1RB0LC_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RD_1LE1RG_0LA---_1LB0RC_0LF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0RC_1LE0RB_1RA0LC_0RB0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0LC_1RE0LB_1LA0RC_0LB0LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_15 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LB_1RA1LF_---0RD_1LD1RG_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RB_1LA1RF_---0LD_1RD1LG_0RC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_16 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LB_1RA1LF_---0RD_1LD1RG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RB_1LA1RF_---0LD_1RD1LG_0RC0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_17 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LB_1RA1LF_---0RD_1LD1RG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RB_1LA1RF_---0LD_1RD1LG_0RE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_18 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LB_1RA1LF_---0RD_1LD1RG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RB_1LA1RF_---0LD_1RD1LG_1RF0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_19 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LB_1RE1LA_0RA0LG_---0RE_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RB_1LE1RA_0LA0RG_---0LE_0LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_20 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LE0LD_1LC1LC_0RA0LC_1RG---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RE0RD_1RC1RC_0LA0RC_1LG---_1LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_21 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RB1LD_0LC1LG_1RG0LA_0RA---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LB1RD_0RC1RG_1LG0RA_0LA---_0RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_22 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RB1LD_0LC1LG_1RG0RA_0RA---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LB1RD_0RC1RG_1LG0LA_0LA---_0RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1900_23 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RB1LD_0LC1LG_1RG0RA_1LB---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LB1RD_0RC1RG_1LG0LA_1RB---_0RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1900_24 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RF0LD_1LA1LC_1RA---_0RG0LD_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LF0RD_1RA1RC_1LA---_0LG0RD_0LB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
