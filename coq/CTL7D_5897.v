(* CTL7D_5897.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5897) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_00 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LG1RD_0RF1RE_1LA1RC_0LG---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RG1LD_0LF1LE_1RA1LC_0RG---_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_01 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LE0RA_0RE0RD_1LF0RG_0LB1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_0RE0LA_0LE0LD_1RF0LG_0RB1LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_02 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LE1RB_0RE0RD_1LF0RG_0LB1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_0RE1LB_0LE0LD_1RF0LG_0RB1LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_03 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA0RB_1RA1LE_0RC0LF_1LG0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RA0LB_1LA1RE_0LC0RF_1RG0RD_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD0LF_1LE0LA_1LD1RE_0RC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD0RF_1RE0RA_1RD1LE_0LC1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5897_05 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RB_0LA0LA_1RF1LD_---0RG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LB_0RA0RA_1LF1RD_---0LG_0LB1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5897_06 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0RB_1LA1LE_0RG0LA_0LD0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD0LB_1RA1RE_0LG0RA_0RD0LE_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_07 : ~halts (TM_from_str "1RB1LB_0LB1RC_1RD1RE_1LA---_1LE0RF_0RC0RG_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RB1LC_1LD1LE_1RA---_1RE0LF_0LC0LG_0LF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5897_08 : ~halts (TM_from_str "1RB1LB_0LC1LD_---1LA_0RF1LE_1RA0LA_0RE1RG_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_---1RA_0LF1RE_1LA0RA_0LE1LG_1RF1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_09 : ~halts (TM_from_str "1RB1LB_0RC0LC_1RD0LG_1RE---_1LA1RF_0LF1RC_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RC_1LD0RG_1LE---_1RA1LF_0RF1LC_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_10 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RC_1LE1LF_---0LF_0LG1LA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1LC_1RE1RF_---0RF_0RG1RA_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_11 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RF_1LE0LA_---1LA_1RD1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1LF_1RE0RA_---1RA_1LD1LG_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_12 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD0RF_0LD1RA_1LE0RA_0RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD0LF_0RD1LA_1RE0LA_0LG0LB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_13 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD0RF_0LD1RA_1LE0RA_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD0LF_0RD1LA_1RE0LA_1LG0LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_14 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RF1RD_0RA1RE_1LA0LC_---0RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LF1LD_0LA1LE_1RA0RC_---0LG_1LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_15 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RF1LD_1LA1LG_---0LD_0RA1RF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LF1RD_1RA1RG_---0RD_0LA1LF_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_16 : ~halts (TM_from_str "1RB1LB_1LC1RE_---1LD_1LA1RA_1RF0LB_1LG0RE_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_---1RD_1RA1LA_1LF0RB_1RG0LE_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_17 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RA1LD_0LE0RA_1RF---_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_1LA1RD_0RE0LA_1LF---_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_18 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RD0RA_0LC1RE_1RA0LF_0RE1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_1LD0LA_0RC1LE_1LA0RF_0LE1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_19 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RA_1LA---_0RG1LF_1RG1LG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LA_1RA---_0LG1RF_1LG1RG_0LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_20 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD1RE_0RB0LA_1RC1RG_0RD0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD1LE_0LB0RA_1LC1LG_0LD0RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_21 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD0RF_1LE0LD_1LA1RF_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD0LF_1RE0RD_1RA1LF_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_22 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_---0LE_1LA1LF_0LB0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_---0RE_1RA1RF_0RB0RG_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_23 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_---0LE_1LF0LB_1LG0LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_---0RE_1RF0RB_1RG0RD_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5897_24 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_---0LE_1LG0LF_1LB0LE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_---0RE_1RG0RF_1RB0RE_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
