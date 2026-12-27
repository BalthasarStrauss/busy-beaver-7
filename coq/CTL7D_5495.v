(* CTL7D_5495.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5495) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_00 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0RA_1LE0LD_0RC0LF_---0LG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1RD0LA_1RE0RD_0LC0RF_---0RG_0LC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_01 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD0LC_1LE1RA_1LF0RE_1RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_0RD0RC_1RE1LA_1RF0LE_1LB1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_02 : ~halts (TM_from_str "1RB1RB_1LC1RA_0LD0LC_1LE0RF_1RF1LG_1LC0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LA_0RD0RC_1RE0LF_1LF1RG_1RC0LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_03 : ~halts (TM_from_str "1RB1RB_1RC1LG_0RD---_0RE1RD_1LF1LC_0LB0LF_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RG_0LD---_0LE1LD_1RF1RC_0RB0RF_0RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_04 : ~halts (TM_from_str "1RB1RB_1RC1RA_0RD0RC_1LE1LF_0LE1LB_1LG---_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_0LD0LC_1RE1RF_0RE1RB_1RG---_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_05 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RA_1LE1LF_1RF0LG_0RC1LD_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0LD0LA_1RE1RF_1LF0RG_0LC1RD_0RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_06 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RC_1RA0LE_1RF1LF_1LC0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LC_1LA0RE_1LF1RF_1RC0RG_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_07 : ~halts (TM_from_str "1RB1RC_1RC0LE_1LD1RG_0RC1LB_1LF0LD_1LD---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1RD1LG_0LC1RB_1RF0RD_1RD---_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_08 : ~halts (TM_from_str "1RB1RD_0LC1LG_0LD1LB_0RE1LD_1RF0LD_1RA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RG_0RD1RB_0LE1RD_1LF0RD_1LA1LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_09 : ~halts (TM_from_str "1RB1RD_0RC1RA_0RD1RC_1LE---_1LF0LG_1RC0LA_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LA_0LD1LC_1RE---_1RF0RG_1LC0RA_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_10 : ~halts (TM_from_str "1RB1RD_1LC---_1RG0RA_1LE1RA_0RC0LF_0LE0LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LG0LA_1RE1LA_0LC0RF_0RE0RD_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_11 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LC1RA_0RE0RB_0RF---_1LG0RD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0RC1LA_0LE0LB_0LF---_1RG0LD_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_12 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RD_0RC1LB_1LD1RF_---1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LD_0LC1RB_1RD1LF_---1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_13 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LC1RA_1LD0RE_---0RF_1LA0RG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RC1LA_1RD0LE_---0LF_1RA0LG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_14 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LG1RA_1LE0RE_1LF0RD_1LB1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RG1LA_1RE0LE_1RF0LD_1RB1LB_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_15 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LB1LD_0RD0LE_0RF1RA_1RE---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RB1RD_0LD0RE_0LF1LA_1LE---_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_16 : ~halts (TM_from_str "1RB1RD_1RC0LE_0RD1LC_1LB0RA_0LF1LF_1LE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_0LD1RC_1RB0LA_0RF1RF_1RE0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_17 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LA1RG_1RA0LE_1RB1LF_1LB1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RA1LG_1LA0RE_1LB1RF_1RB1RE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_18 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD---_0LF1RA_1LF0RE_1LD0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD---_0RF1LA_1RF0LE_1RD0RG_0LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_19 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RA_1LC0LF_0RA0RD_0LG0LF_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LA_1RC0RF_0LA0LD_0RG0RF_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5495_20 : ~halts (TM_from_str "1RB1RE_0RC0RB_0RD0RA_1LE0LF_0LF---_1RC0LG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_0LD0LA_1RE0RF_0RF---_1LC0RG_1RF1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_21 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1LG_0LE0LD_0RF1LC_1RA---_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD1RG_0RE0RD_0LF1RC_1LA---_1LG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_22 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD0LB_0RE1LD_1RA0LD_1LG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD0RB_0LE1RD_1LA0RD_1RG0LE_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_0LB1LE_0LD0RF_0RG1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LE0RD_0RB1RE_0RD0LF_0LG1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5495_24 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1LE_0LF0RF_0RG1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD1RA_0RC1RE_0RF0LF_0LG1LB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
