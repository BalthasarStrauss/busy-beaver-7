(* CTL7D_4562.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4562) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_00 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LE1LD_0RE0LB_1RA1RC_1RG---_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RE1RD_0LE0RB_1LA1LC_1LG---_0RA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_01 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1RD_1LB0LD_0RE0RF_1LG0LB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA1LD_1RB0RD_0LE0LF_1RG0RB_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_02 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RD1RB_1LA0RB_---1LF_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0LD1LB_1RA0LB_---1RF_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_1RC1LF_1RF---_1RC0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_1LC1RF_1LF---_1LC0RF_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_04 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LB_1RE1LG_0RA0RE_1LD0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RB_1LE1RG_0LA0LE_1RD0RG_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4562_05 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LD0LC_1RB1LE_1RA0LE_1RG---_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1RD0RC_1LB1RE_1LA0RE_1LG---_0RA1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE1LA_0RA0LF_1LG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0RE1RA_0LA0RF_1RG1LB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4562_07 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA1LD_0RE0LC_0LA0LC_1LE0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA1RD_0LE0RC_0RA0RC_1RE0LG_---1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF1LD_0LE0LC_1RE0LA_1RB1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF1RD_0RE0RC_1LE0RA_1LB1RG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_09 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RF0LD_1RE0RE_1LE1LB_1RA0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_0LF0RD_1LE0LE_1RE1RB_1LA0LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_10 : ~halts (TM_from_str "1RB1LA_1RC1LC_0RD0LF_1RE0RB_0LA1LE_---1LG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RC_0LD0RF_1LE0LB_0RA1RE_---1RG_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_11 : ~halts (TM_from_str "1RB1LB_0LC1LG_0RD1LD_1RE0LF_1RF0RE_1LD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RG_0LD1RD_1LE0RF_1LF0LE_1RD0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_12 : ~halts (TM_from_str "1RB1LB_0RC0LD_0LD0RA_0LE1LG_0LF1LE_1RA---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_0RD0LA_0RE1RG_0RF1RE_1LA---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_13 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_1RG0LE_0RF1LF_0LA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_1LG0RE_0LF1RF_0RA1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_14 : ~halts (TM_from_str "1RB1LC_0LC0LD_1RG1LD_0LE1RB_1RF---_0RF0RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RD_1LG1RD_0RE1LB_1LF---_0LF0LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_15 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1LF_0LB0LG_0RD0RE_1LD---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD1RF_0RB0RG_0LD0LE_1RD---_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_16 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LB_1LE1RC_1LF0RE_0LA0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RB_1RE1LC_1RF0LE_0RA0RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_17 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD---_1RE0RD_0LB0LG_1LG1LA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD---_1LE0LD_0RB0RG_1RG1RA_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_18 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RD1LB_0RA0LE_1LG0LF_1RD---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LD1RB_0LA0RE_1RG0RF_1LD---_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_19 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RD_1RG0LA_0LF1LA_1RB1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LD_1LG0RA_0RF1RA_1LB1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_20 : ~halts (TM_from_str "1RB1LE_1RC1LE_1LD0RD_1RG0LA_0LF1LB_1RF1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RE_1RD0LD_1LG0RA_0RF1RB_1LF1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_21 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_1RE0RA_1LB1RC_0LF1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_1LE0LA_1RB1LC_0RF1RG_0RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_22 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LF1LD_1LE1RG_1LA---_0RD0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RF1RD_1RE1LG_1RA---_0LD0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_23 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0LE_1RE1LA_0RF1LC_1LE1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0RE_1LE1RA_0LF1RC_1RE1LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4562_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LA_0LE0RF_0RA1LD_0LE0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RA_0RE0LF_0LA1RD_0RE0RF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
