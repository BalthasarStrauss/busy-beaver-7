(* CTL7D_1011.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1011) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_00 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_1RE0LC_0LF0RA_---1LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LE1RA_1LE0RC_0RF0LA_---1RG_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1011_01 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_1LB1LE_1LF0LD_0RG1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_1RB1RE_1RF0RD_0LG1LF_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LD_0LE1LG_1LC0LE_---0RB_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RD_0RE1RG_1RC0RE_---0LB_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LD_1LA1LE_1LB0LC_1LD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RD_1RA1RE_1RB0RC_1RD0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1011_04 : ~halts (TM_from_str "1RB1LD_1LC1RC_1LE1RA_---0RB_1RB0LF_0LG0LD_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1RE1LA_---0LB_1LB0RF_0RG0RD_1LE1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_05 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RG0LD_1RE1LA_1RD0RF_0LC1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1LG0RD_1LE1RA_1LD0LF_0RC1LF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_06 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RG0LD_1RE1LA_1RE0RF_0LC1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1LG0RD_1LE1RA_1LE0LF_0RC1LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1011_07 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LD0LC_1RE1RB_0RA1RF_0RE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_0RD0RC_1LE1LB_0LA1LF_0LE1LG_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_08 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LG1LA_1RE0LC_1RF0LE_0RB1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_0RG1RA_1LE0RC_1LF0RE_0LB1RF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_09 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LE0RB_1RC0RG_1RG1LF_---1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RE0LB_1LC0LG_1LG1RF_---1RE_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_10 : ~halts (TM_from_str "1RB1LD_1LC1RD_1RB0LB_0LA0RE_1RG1RF_0RD---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1LB0RB_0RA0LE_1LG1LF_0LD---_0LC1LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_11 : ~halts (TM_from_str "1RB1LD_1LC1RD_1RG1LA_0RE0LC_0RA1RF_0RC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1LG1RA_0LE0RC_0LA1LF_0LC0RF_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_12 : ~halts (TM_from_str "1RB1LD_1LC1RD_1RG1LA_0RE0LC_0RA1RF_0RC1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1LG1RA_0LE0RC_0LA1LF_0LC1LA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_13 : ~halts (TM_from_str "1RB1LD_1LC1RE_---0RD_0RG1LA_0LF1RC_0LA1LF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---0LD_0LG1RA_0RF1LC_0RA1RF_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_14 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_0LA1RB_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_0RA1LB_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_15 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_0RA1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_0LA1LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_16 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_0RA1RB_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_0LA1LB_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_17 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_0RD1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_0LD1LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_18 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_0RD1RB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_0LD1LB_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_19 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_1LE1RB_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_1RE1LB_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_20 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_1LF1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_1RF1LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_21 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_1RB0LE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_1LB0RE_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_22 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_1RB1RB_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_1LB1LB_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_23 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0RE_0RF1LG_0LG1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0LE_0LF1RG_0RG1LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1011_24 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0RE_0RF1LG_0RG1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0LE_0LF1RG_0LG1LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
