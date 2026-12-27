(* CTL7D_5964.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5964) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_00 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LE0RD_0RG0RB_1LA0LC_1LE---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0RE0LD_0LG0LB_1RA0RC_1RE---_1LD1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RF_0RB0LG_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LF_0LB0RG_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_02 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RF_0RD0LG_0LC0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LF_0LD0RG_0RC0RE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5964_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_0RE0LG_0RA1RA_1LD0LF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_0LE0RG_0LA1LA_1RD0RF_0RD0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD---_1LE0RE_1LA1RE_0RA1LG_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD---_1RE0LE_1RA1LE_0LA1RG_0RB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD1RA_0RE1LE_---0LA_1RG1LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD1LA_0LE1RE_---0RA_1LG1RG_0LC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_06 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RB1LC_1RE1RA_1LF0RF_---0RG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LB1RC_1LE1LA_1RF0LF_---0LG_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_07 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1LE_1LE1LF_0RB1LA_1RA1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1RE_1RE1RF_0LB1RA_1LA1RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_08 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RC_1LE---_1RA1LF_1LE0LC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LC_1RE---_1LA1RF_1RE0RC_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_09 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RA_1LF0LC_1RB---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LA_1RF0RC_1LB---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_10 : ~halts (TM_from_str "1RB0LG_1LC1RD_---0LD_1RA0LE_0RF1LF_0RF0LA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_---0RD_1LA0RE_0LF1RF_0LF0RA_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_11 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RF_1RE1LE_0RF0RA_1LG0RG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LF_1LE1RE_0LF0LA_1RG0LG_0RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_12 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_1RD1LE_---0LF_1LG1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_1LD1RE_---0RF_1RG1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_13 : ~halts (TM_from_str "1RB0RA_0LC---_1LE1RD_1RC1LA_0LG0LF_0RG0LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC---_1RE1LD_1LC1RA_0RG0RF_0LG0RE_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_14 : ~halts (TM_from_str "1RB0RA_0LC---_1LE1RD_1RC1LA_1LG0LF_0RD0LE_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC---_1RE1LD_1LC1RA_1RG0RF_0LD0RE_1LG1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_15 : ~halts (TM_from_str "1RB0RA_0RC0RE_0LD0LG_1LE0LD_1LF0LC_1RA0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_0RD0RG_1RE0RD_1RF0RC_1LA0LA_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_16 : ~halts (TM_from_str "1RB0RA_0RC1LC_1LD0LG_1LE---_0RA1RF_0LB0LF_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RC_1RD0RG_1RE---_0LA1LF_0RB0RF_1LE1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_17 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LA0RF_1LE1RB_0LC0LF_0LD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LD_1RA0LF_1RE1LB_0RC0RF_0RD0LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_18 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0LB_0LE0LC_1LA0LB_0LG1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1RD0RB_0RE0RC_1RA0RB_0RG1LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LA0LD_1LE0LG_1LF---_0LC0LE_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1RA0RD_1RE0RG_1RF---_0RC0RE_1LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_20 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_1LE---_1RF0LF_0LG0RA_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RE0RD_1RE---_1LF0RF_0RG0LA_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_21 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RE0LD_1LC1LD_0LG0LF_1LE1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LE0RD_1RC1RD_0RG0RF_1RE1LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_22 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LA0LD_1LE1LE_1LF1RG_0LC0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_1RA0RD_1RE1RE_1RF1LG_0RC0RE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LE0LD_1RC1LF_1LA1LB_---0LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RE0RD_1LC1RF_1RA1RB_---0RG_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5964_24 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LE1LD_1LA0LC_0LF0LD_1RG0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LB_0RE1RD_1RA0RC_0RF0RD_1LG0RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
