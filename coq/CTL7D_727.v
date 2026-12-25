(* CTL7D_727.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 727) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RA_1RB1LE_0LF1LA_1LB0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LA_1LB1RE_0RF1RA_1RB0RG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0LF_1RA1LA_0RA0RF_0LG0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0RF_1LA1RA_0LA0LF_0RG0LG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_0RB0LE_1LC0LE_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LE_0LB0RE_1RC0RE_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RB_1LA1LE_1LD1LD_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LB_1RA1RE_1RD1RD_1LG1LC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD---_0RG1LE_0RE0LF_1RD1LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD---_0LG1RE_0LE0RF_1LD1RF_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_05 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD1RA_1LE1LD_0LF0LE_1RF0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD1LA_1RE1RD_0RF0RE_1LF0LC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_06 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RG_0RF0LA_0LG1RD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LG_0LF0RA_0RG1LD_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_07 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE1RG_1RF0LA_1RB0RB_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE1LG_1LF0RA_1LB0LB_0RG0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_08 : ~halts (TM_from_str "1RB0LE_0LC---_1LD0RB_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RD0LB_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_09 : ~halts (TM_from_str "1RB0LE_0LC---_1RC1LD_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LC1RD_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_10 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RG1RD_1RE0RA_0LF1LF_1LA1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_0LG1LD_1LE0LA_0RF1RF_1RA1RF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_11 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RG1RD_1LE0RA_0LF1LF_1LA1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1LG1LD_1RE0LA_0RF1RF_1RA1RF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_12 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LE1LA_0RC1LD_1LF0LG_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RE1RA_0LC1RD_1RF0RG_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_13 : ~halts (TM_from_str "1RB0LE_0LC1RC_0RG1RD_0RE---_1LE1RF_1RA0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_0LG1LD_0LE---_1RE1LF_1LA0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_14 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE1RD_0RC1RB_1LA1LE_0RG1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1LE1LD_0LC1LB_1RA1RE_0LG1LD_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_15 : ~halts (TM_from_str "1RB0LE_0LC1RG_0RA0LD_0LE1LF_1RC1LE_1LD1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_0LA0RD_0RE1RF_1LC1RE_1RD1RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_16 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LG_1RE0LC_1RF0RD_1LC1RA_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0RG_1LE0RC_1LF0LD_1RC1LA_0RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_17 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RC_1RF0LD_1LG1RA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LE_0RA0LC_1LF0RD_1RG1LA_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_18 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA1LD_0RF0LG_1LC1LB_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LE_0RA1RD_0LF0RG_1RC1RB_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_19 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_0RE0RF_1LF1LG_0LA0RA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LF_0LE0LF_1RF1RG_0RA0LA_0RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_20 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LC0RD_0RB1LE_0LF1LE_1RG0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1RC0LD_0LB1RE_0RF1RE_1LG0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_21 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD0LA_1LE1RG_0RF1LA_1LC---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD0RA_1RE1LG_0LF1RA_1RC---_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_22 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RF_1RA1LD_---0LF_0RA1LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LF_1LA1RD_---0RF_0LA1RG_1RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_727_23 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_0LA---_1LA0LA_0RG1RD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_0RA---_1RA0RA_0LG1LD_1RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_727_24 : ~halts (TM_from_str "1RB0LE_0RC0RD_0LD0LC_1LA1RF_0LD0LA_1RG---_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_0RD0RC_1RA1LF_0RD0RA_1LG---_1RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
