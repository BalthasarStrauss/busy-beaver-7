(* CTL7D_553.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 553) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_00 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0LB1LC_0RB1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0RB1RC_0LB1RG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_01 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA0LD_1RE0LG_0LF0RC_---1RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA0RD_1LE0RG_0RF0LC_---1LG_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_02 : ~halts (TM_from_str "1RB0RB_1RC0LB_1RD1RF_1LE1RG_1LF0LE_0LA1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1LD1LF_1RE1LG_1RF0RE_0RA1RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_03 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD1RE_1LB1RC_1RF0LB_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD1LE_1RB1LC_1LF0RB_1RE0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_04 : ~halts (TM_from_str "1RB0RB_1RC0RE_1RD1RG_0LB0RA_1LE1LF_0LB0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1LD1LG_0RB0LA_1RE1RF_0RB0RF_---0LF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_05 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD1RA_0LE0RG_1LF0LF_---1LG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD1LA_0RE0LG_1RF0RF_---1RG_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_06 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD1RG_1LE0LB_0LF---_1LB1LF_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD1LG_1RE0RB_0RF---_1RB1RF_0LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_07 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0LD_1LC1LE_0RF1RA_---1RG_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RA0RD_1RC1RE_0LF1LA_---1LG_1LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_08 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LB0RA_1RF0RE_---1LC_1RB0LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RB0LA_1LF0LE_---1RC_1LB0RG_0RD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_553_09 : ~halts (TM_from_str "1RB0RB_1RC1LD_1RD0RA_1LE1RE_1RF0LB_0RA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1LD0LA_1RE1LE_1LF0RB_0LA0LG_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_10 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD1RC_1LF1LB_1RA0LD_1LE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD1LC_1RF1RB_1LA0RD_1RE1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_11 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD1RF_1LB0LD_1LA0LB_1RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD1LF_1RB0RD_1RA0RB_1LG0LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_12 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD1RF_1LB0LD_1RD0LB_1RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD1LF_1RB0RD_1LD0RB_1LG0LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_13 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD---_0RA1RE_0RG0LB_0LE0LF_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD---_0LA1LE_0LG0RB_0RE0RF_1LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_14 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD0RE_1LF0LC_0RF1RC_1RA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD0LE_1RF0RC_0LF1LC_1LA1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_15 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD1LC_---1LE_0LF0LE_1RG1RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD1RC_---1RE_0RF0RE_1LG1LA_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_16 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD---_1RE1RB_1RF0RD_1LA0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1LD---_1LE1LB_1LF0LD_1RA0RG_1LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_17 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD0LG_1RE1RB_1RF0RD_1LA0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1LD0RG_1LE1LB_1LF0LD_1RA0RC_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_18 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD0RD_1RE1RB_1RF---_1LA0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1LD0LD_1LE1LB_1LF---_1RA0RG_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_19 : ~halts (TM_from_str "1RB0RB_1RC1LG_0LD1RA_0LE1LD_0LF0LG_1LA---_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_0RD1LA_0RE1RD_0RF0RG_1RA---_0RB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_553_20 : ~halts (TM_from_str "1RB0RB_1RC1LG_0RD1RA_1LE0LB_1RF---_1RC1LF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_0LD1LA_1RE0RB_1LF---_1LC1RF_0RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_21 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD0RA_0RC0LE_1LD0RF_1RE---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD0LA_0LC0RE_1RD0LF_1LE---_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_22 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD0RG_0LA0LE_1LD1LF_1LB---_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD0LG_0RA0RE_1RD1RF_1RB---_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_23 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD1RD_1LE0LA_---1RF_1LG1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD1LD_1RE0RA_---1LF_1RG1RF_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_553_24 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1RF_---0LE_0LG1LF_1RA1RD_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD1LF_---0RE_0RG1RF_1LA1LD_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
