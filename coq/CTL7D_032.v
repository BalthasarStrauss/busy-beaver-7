(* CTL7D_032.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 32) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_---1LD_1LA0LF_1RA1RE_1LG0LG_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---1RD_1RA0RF_1LA1LE_1RG0RG_1RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LD_1LA0LG_1RF1LA_1LC0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD0RD_1RA0RG_1LF1RA_1RC0LB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_02 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG1LD_1LA0LF_1RA1RE_0LG0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG1RD_1RA0RF_1LA1LE_0RG0RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RA0LD_1LA0LG_1RF1LA_0LF0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LA0RD_1RA0RG_1LF1RA_0RF0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RA0LD_1LA0LG_1RF1LA_1LC0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LA0RD_1RA0RG_1LF1RA_1RC0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RA0LD_1LA0LG_1RF1LA_1LC0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LA0RD_1RA0RG_1LF1RA_1RC0LB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RD0LC_1LA0LG_1RE1RF_1LG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LD0RC_1RA0RG_1LE1LF_1RG0RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_07 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RG1LD_1LA0LF_1RA1RE_0RG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LG1RD_1RA0RF_1LA1LE_0LG0RC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA1LD_0LC1RB_1RF0RD_0RG0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA1RD_0RC1LB_1LF0LD_0LG0LD_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_09 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC0LD_1LA0LG_1RF1LA_0LD0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC0RD_1RA0RG_1LF1RA_0RD0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_10 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LC1LD_1LA0LF_1RA1RE_1LG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RC1RD_1RA0RF_1LA1LE_1RG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_11 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LF0LD_1LA0LF_1RE1RC_---0LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RF0RD_1RA0RF_1LE1LC_---0RG_0LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_12 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LG1LD_1LA0LF_1RA1RE_1LC0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RG1RD_1RA0RF_1LA1LE_1RC0RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_13 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LG1LD_1LA0LF_1RA1RE_1LG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RG1RD_1RA0RF_1LA1LE_1RG0RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_14 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LA1LD_0LE0LG_0RF0LF_0RB1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RA1RD_0RE0RG_0LF0RF_0LB1LF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_15 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LA1LD_0LE0LG_0RF0LF_0RB1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RA1RD_0RE0RG_0LF0RF_0LB1LF_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_16 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LA1LD_0LE0LG_0RF0LF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RA1RD_0RE0RG_0LF0RF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_17 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LA1LD_0LE0LG_1LF0LF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RA1RD_0RE0RG_1RF0RF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_032_18 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE0LD_0LC1LE_1RA1RA_1RG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE0RD_0RC1RE_1LA1LA_1LG---_0LB1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_19 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LC1LD_0RD0LE_1LA---_1RG1LA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RC1RD_0LD0RE_1RA---_1LG1RA_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_20 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LA1LD_1RC0LE_1LF0LG_0RB---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0RA1RD_1LC0RE_1RF0RG_0LB---_0LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_21 : ~halts (TM_from_str "1RB0LA_1LC0RG_0RA0RD_---1LE_0LF0RB_1LA0LC_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0LA0LD_---1RE_0RF0LB_1RA0RC_1LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_22 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RD0LB_1LA0LE_0LC0RF_1RC---_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1LD0RB_1RA0RE_0RC0LF_1LC---_0LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_23 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RD1LA_1RF1RE_1RE0RD_0RG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_1LD1RA_1LF1LE_1LE0LD_0LG0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_032_24 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RD1LA_1RF1RE_1RG0RD_1RB0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_1LD1RA_1LF1LE_1LG0LD_1LB0RC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
