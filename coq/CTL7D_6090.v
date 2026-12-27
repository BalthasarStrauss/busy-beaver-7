(* CTL7D_6090.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6090) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_00 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD1LF_0LE0RA_0LA1LD_1LD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD1RF_0RE0LA_0RA1RD_1RD0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_01 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD0LG_1LE0LE_1LA0LF_1RB---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LA_1RD0RG_1RE0RE_1RA0RF_1LB---_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_02 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0LE_0RC1LE_1LF0LC_0RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0RE_0LC1RE_1RF0RC_0LA0RD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0LE0LG_0RF1RA_0RB---_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0RE0RG_0LF1LA_0LB---_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF1LA_0RB1LE_0RC0LG_1LE---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1RF1RA_0LB1RE_0LC0RG_1RE---_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LA0LD_0LC0LG_1RF0LC_1RB0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1RA0RD_0RC0RG_1LF0RC_1LB0LB_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_06 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF0LD_0LE0LC_0RF1RB_0RC1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1LF0RD_0RE0RC_0LF1LB_0LC1LA_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_07 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LD0LD_1LE1LA_1RB0LG_---1RA_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1RD0RD_1RE1RA_1LB0RG_---1LA_0RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RA0LD_1LE1LF_1RA0LC_0RG1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LA0RD_1RE1RF_1LA0RC_0LG1LF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_09 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE0LG_1LF---_0LC0LE_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE0RG_1RF---_0RC0RE_0LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_10 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_0LE0LC_1LA0LF_1LG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RB_0RE0RC_1RA0RF_1RG1LE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LA1LD_1LE0LG_1LB0LC_0LF0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RA1RD_1RE0RG_1RB0RC_0RF0LE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RA_1LF---_0LC0LE_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0LA_1RF---_0RC0RE_1RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_13 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RG_1LF0LE_0RB0LD_1RF0RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1RD0LG_1RF0RE_0LB0RD_1LF0LG_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_14 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RA_1LF0LE_1LD0LG_1LC0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB0LA_1RF0RE_1RD0RG_1RC0LD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_15 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD0RF_1LB0LE_0RB0LD_0LA0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1RD0LF_1RB0RE_0LB0RD_0RA0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_16 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0RG_1LA0LE_0RB0LD_1RC---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD0LG_1RA0RE_0LB0RD_1LC---_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_17 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RG_1LA0LE_0RG0LD_1RC---_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LG_1RA0RE_0LG0RD_1LC---_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_18 : ~halts (TM_from_str "1RB0RB_0RC---_1LB1LD_0RE1LF_1LD1RE_1RE0LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RB1RD_0LE1RF_1RD1LE_1LE0RG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_19 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD0RB_0LD1RA_1LF---_0LG0RA_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD0LB_0RD1LA_1RF---_0RG0LA_1RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_20 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD0RF_1LE---_0LE0RA_1LF1LA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_0LD0LF_1RE---_0RE0LA_1RF1RA_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_21 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD0RF_1LE---_0LE1RA_1LF0RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_0LD0LF_1RE---_0RE1LA_1RF0LG_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_22 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1RC0LE_0LA1LF_0LG1LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1LC0RE_0RA1RF_0RG1RB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_23 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LA0LB_0LG1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1RA0RB_0RG1RD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6090_24 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RD_0RA1LC_1LG1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_1RE1LD_0LA1RC_1RG1RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
