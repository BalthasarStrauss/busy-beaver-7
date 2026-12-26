(* CTL7D_1733.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1733) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_00 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE1RA_0LF---_0RB0LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_0LD0LG_1RE1LA_0RF---_0LB0RG_1RB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_01 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD---_0LG1RA_0LB1RD_0LG1LF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD---_0RG1LA_0RB1LD_0RG1RF_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_02 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD---_1RA1LE_0RG0LD_1RE0LB_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD---_1LA1RE_0LG0RD_1LE0RB_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_03 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD---_1RA1LE_0RG0LD_1RG0LB_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD---_1LA1RE_0LG0RD_1LG0RB_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_04 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RA_1LE0LD_1RB0LB_0LG1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0LA_1RE0RD_1LB0RB_0RG1RB_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_05 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RB_0LD0RA_1LF0RG_1LB0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0LB_0RD0LA_1RF0LG_1RB0RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_06 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RF_1LE1LA_---1LD_1RG1LB_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0LF_1RE1RA_---1RD_1LG1RB_1RD0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_07 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RF_1LF0RA_1LC0LD_---1LG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LF_1RF0LA_1RC0RD_---1RG_1LD0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_08 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RA_0LA0LC_1LB---_1RG0LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD0LA_0RA0RC_1RB---_1LG0RG_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_09 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RD_1LE0RF_1RA1LB_1RG0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD0LD_1RE0LF_1LA1RB_1LG0RE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1733_10 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RG_0RE---_1LF0RA_1LB1LE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD0LG_0LE---_1RF0LA_1RB1RE_0LG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1733_11 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD1LA_0RE---_1LA0RG_1LB1LF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD1RA_0LE---_1RA0LG_1RB1RF_0RC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_12 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD1RF_0LA0RA_1LF---_0RC1LG_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD1LF_0RA0LA_1RF---_0LC1RG_0RD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_13 : ~halts (TM_from_str "1RB1RE_1RC0LG_0RD0RB_1LE1RF_1RF---_0RA1LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_0LD0LB_1RE1LF_1LF---_0LA1RG_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_14 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD---_1LC0LE_1RF1LE_0RA0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD---_1RC0RE_1LF1RE_0LA0LD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_15 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD---_1LD0LE_1RF1LE_0RA0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD---_1RD0RE_1LF1RE_0LA0LD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_16 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD---_1LD0LE_1RF1LE_0RA0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD---_1RD0RE_1LF1RE_0LA0LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_17 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD---_1LG0LE_1RF1LE_0RA0RD_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD---_1RG0RE_1LF1RE_0LA0LD_1RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_18 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD0LC_1RE0LC_0RA0RF_0LG---_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD0RC_1LE0RC_0LA0LF_0RG---_1LG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_19 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD0RB_---1LE_1RF0LB_1RE1RA_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD0LB_---1RE_1LF0RB_1LE1LA_1RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_20 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD0RF_0RA0LE_---0LF_1LB0LD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD0LF_0LA0RE_---0RF_1RB0RD_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1733_21 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1LC_1RA0LC_0RA1RF_1RG0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD1RC_1LA0RC_0LA1LF_1LG0LD_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_22 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1RA_1LE0LD_1LF0RF_0RB1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD1LA_1RE0RD_1RF0LF_0LB1RD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_23 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1RG_1LG0RA_1LF0LD_1RD0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD1LG_1RG0LA_1RF0RD_1LD0RF_---1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1733_24 : ~halts (TM_from_str "1RB1RE_1RC0LG_1RD0RC_1RE0LF_1LD0RG_---1LA_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1LD0LC_1LE0RF_1RD0LG_---1RA_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
