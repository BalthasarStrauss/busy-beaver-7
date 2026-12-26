(* CTL7D_2026.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2026) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_00 : ~halts (TM_from_str "1RB1RG_1LC---_1RC1LD_0LE0LC_1RF1RB_0RA1RF_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LC1RD_0RE0RC_1LF1LB_0LA1LF_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_01 : ~halts (TM_from_str "1RB1RG_1LC---_1RD0LC_0RE0LG_1RA0LF_1LE1LF_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LD0RC_0LE0RG_1LA0RF_1RE1RF_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_02 : ~halts (TM_from_str "1RB1RG_1LC---_1RD0LC_0RE1RD_1RA0LF_1LE1LF_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LD0RC_0LE1LD_1LA0RF_1RE1RF_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_03 : ~halts (TM_from_str "1RB1RG_1LC---_1RD0LD_1RE0LF_1LF1LE_0LA0RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LD0RD_1LE0RF_1RF1RE_0RA0LA_1RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_04 : ~halts (TM_from_str "1RB1RG_1LC---_1RD1LC_0RA0RE_0LE1LF_1RA0LC_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LD1RC_0LA0LE_0RE1RF_1LA0RC_1RE0LC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_05 : ~halts (TM_from_str "1RB1RG_1LC---_1RD1LC_1LF0RE_1LG0LF_0RC0LE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LD1RC_1RF0LE_1RG0RF_0LC0RE_1LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_06 : ~halts (TM_from_str "1RB1RG_1LC---_1RD1RC_1LE0RC_1LF0LE_0RA0LD_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LD1LC_1RE0LC_1RF0RE_0LA0RD_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_07 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_0LC0LA_0RF1LC_0RA1RG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE0RD_0RC0RA_0LF1RC_0LA1LG_1RD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2026_08 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC1LF_1RA0RC_1LD0LC_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE0RD_1RC1RF_1LA0LC_1RD0RC_1LC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_09 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0RD_1RA0LE_1LF0RG_1LC1LD_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE0LD_1LA0RE_1RF0LG_1RC1RD_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_10 : ~halts (TM_from_str "1RB1RG_1LC---_1RF0LD_1LE1LB_0LC1RC_0RG0RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LF0RD_1RE1RB_0RC1LC_0LG0LA_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_11 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_0RE0LF_1LF1RF_1RG1LC_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_0LE0RF_1RF1LF_1LG1RC_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_12 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1LE1LB_1RF0LE_0LC1RA_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_1RE1RB_1LF0RE_0RC1LA_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_13 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1RE0LE_0RF1LC_1LA0LF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_1LE0RE_0LF1RC_1RA0RF_1RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_14 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1RE0LE_1RF1LC_1LB0LG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_1LE0RE_1LF1RC_1RB0RG_1RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_15 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1RE1LA_0RF1LC_1LA1RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_1LE1RA_0LF1RC_1RA1LE_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2026_16 : ~halts (TM_from_str "1RB1RG_1LC0LA_0RD1LB_---0RE_1RG1LF_1RD0LE_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_0LD1RB_---0LE_1LG1RF_1LD0RE_0RC1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_17 : ~halts (TM_from_str "1RB1RG_1LC0LA_0RE0LD_0LC1LF_1RE0RA_0LC0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_0LE0RD_0RC1RF_1LE0LA_0RC0LC_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_18 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LA1RD_0RC1LE_---0LF_1RD0LD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RA1LD_0LC1RE_---0RF_1LD0RD_1RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_19 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LA1RD_0RC1LE_---0LF_1RD1LA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RA1LD_0LC1RE_---0RF_1LD1RA_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2026_20 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LD0LC_0RE1RF_1RA1RD_1RB0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RD0RC_0LE1LF_1LA1LD_1LB0RB_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_21 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LF0LD_0RE1LF_1LB---_0RA0LC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RF0RD_0LE1RF_1RB---_0LA0RC_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_22 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LG1RD_0RC1LE_---0LF_1RD1LA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RG1LD_0LC1RE_---0RF_1LD1RA_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_23 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RD0LB_0RE0LE_0RF1RC_1RA1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1LD0RB_0LE0RE_0LF1LC_1LA1RB_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2026_24 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RD1LB_---1RE_0RF0RD_0LA0RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1LD1RB_---1LE_0LF0LD_0RA0LA_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
