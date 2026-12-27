(* CTL7D_2727.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2727) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_00 : ~halts (TM_from_str "1RB1RD_0LC1LE_---1RD_1LB1RF_1LF0LA_1RA1LG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RE_---1LD_1RB1LF_1RF0RA_1LA1RG_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_01 : ~halts (TM_from_str "1RB1RD_1LC---_0LE0RA_1LE0RG_1LF1LD_0LA1LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RE0LA_1RE0LG_1RF1RD_0RA1RB_1LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_02 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RG0RA_1LE1RC_1LB1LF_0RG0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LG0LA_1RE1LC_1RB1RF_0LG0LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_03 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE1RG_0RC0RE_0LB0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE1LG_0LC0LE_0RB0RD_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2727_04 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RA1LA_1RB0LE_0LG0LF_1LE0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LA1RA_1LB0RE_0RG0RF_1RE0RD_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_05 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LE0RG_---1LF_1LB1RB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RE0LG_---1RF_1RB1LB_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_06 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RF0LD_1RE0LC_1LD0RG_1LG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LF0RD_1LE0RC_1RD0LG_1RG1LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_07 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LA0LD_1RE0LD_0RF1RG_0RB1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_0RA0RD_1LE0RD_0LF1LG_0LB1LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_08 : ~halts (TM_from_str "1RB1RD_1LC1RC_1RG1LA_1LF0LE_1LD0RF_1RA1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LC_1LG1RA_1RF0RE_1RD0LF_1LA1RD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_09 : ~halts (TM_from_str "1RB1RD_1LC1RD_1LF0LD_1LE0RA_1LF1LD_1LG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LD_1RF0RD_1RE0LA_1RF1RD_1RG0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_10 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LF0LD_1LE---_0RA0RF_0LG0LC_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1RF0RD_1RE---_0LA0LF_0RG0RC_0LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_11 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LA1RA_0RF1LE_1LB0LD_1RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RA1LA_0LF1RE_1RB0RD_1LE1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_12 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD0LE_1LE1RF_1RD1LC_0RG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1LD0RE_1RE1LF_1LD1RC_0LG0LA_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_13 : ~halts (TM_from_str "1RB1RD_1RC0RB_1RD0LE_1LC1RF_0LA0LF_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_1LD0RE_1RC1LF_0RA0RF_1RE0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_14 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LC_1LG1RE_1LC1RF_0RB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RC_1RG1LE_1RC1LF_0LB0RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2727_15 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA0RA_1LG1LE_1LC0LE_---0RA_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA0LA_1RG1RE_1RC0RE_---0LA_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_16 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0LE_0RF0LC_1LF1LC_1RF1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0RE_0LF0RC_1RF1RC_1LF1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_17 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1LF_---0LE_1LB1LE_1RB1RF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD1RF_---0RE_1RB1RE_1LB1LF_1LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_18 : ~halts (TM_from_str "1RB1RD_1RC1RF_0RD0RB_1LD0LE_1LB0LA_---1RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_0LD0LB_1RD0RE_1RB0RA_---1LG_0LD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_19 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA0LF_1LD0RG_1RB0LD_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA0RF_1RD0LG_1LB0RD_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_20 : ~halts (TM_from_str "1RB1RE_0LC0RA_0RE0RD_0LC---_1LF0LB_0LG0LE_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_0LE0LD_0RC---_1RF0RB_0RG0RE_1RA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_21 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LC_---1RA_1LF1RB_1LG0LB_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_1LD1RC_---1LA_1RF1LB_1RG0RB_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_22 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RE_1LB0LA_0RF0RD_0LB1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LE_1RB0RA_0LF0LD_0RB1LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2727_23 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD1RB_0LE0RD_1LF1RG_0LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_0LD1LB_0RE0LD_1RF1LG_0RA0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2727_24 : ~halts (TM_from_str "1RB1RE_0RC0LG_1RD---_1LE0LB_0RA0LF_1LG0LC_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RG_1LD---_1RE0RB_0LA0RF_1RG0RC_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
