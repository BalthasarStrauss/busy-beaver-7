(* CTL7D_921.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 921) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_00 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0RE_1LE0LD_1RA0LD_1RC---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0LE_1RE0RD_1LA0RD_1LC---_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_01 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD1LD_1LE1LB_1RA0LC_1RG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_0RD1RD_1RE1RB_1LA0RC_1LG1LA_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_02 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0RG_0LE0LE_1LF0LF_1RA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0LG_0RE0RE_1RF0RF_1LA0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_03 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0RB_1LE---_1LF0LF_1RC0LE_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD0LB_1RE---_1RF0RF_1LC0RE_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_04 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD---_0RA1LE_1LG1LF_0LE0LC_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD---_0LA1RE_1RG1RF_0RE0RC_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_05 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RC_0LF0LE_1RF1LF_1RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LC_0RF0RE_1LF1RF_1LA0RD_1LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_06 : ~halts (TM_from_str "1RB0RG_0LC---_1LE0LD_0LE1LC_1RF1LE_1LD1RA_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RE0RD_0RE1RC_1LF1RE_1RD1LA_0LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_07 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LD0RB_1RE1LC_1LF---_1LB1RA_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RC_0RD0LB_1LE1RC_1RF---_1RB1LA_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_08 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RA0LD_1RE1LB_0RF0RB_1LD1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RF_1LA0RD_1LE1RB_0LF0LB_1RD1RC_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_09 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RE0LD_1LC1LD_0RF0RA_0RG1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LE0RD_1RC1RD_0LF0LA_0LG1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_10 : ~halts (TM_from_str "1RB0RG_0LC1LC_0LD1LC_1RE0LE_1RF1LG_1LB1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RC_0RD1RC_1LE0RE_1LF1RG_1RB1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_11 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0RE1LA_1LF0LB_1LG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_0LE1RA_1RF0RB_1RG---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_12 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_1RE1LA_1LF0LA_0LC1LF_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_1LE1RA_1RF0RA_0RC1RF_0LF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_13 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_1RE1LA_1LF0LA_0LC1LF_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_1LE1RA_1RF0RA_0RC1RF_1LD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_14 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1RE1LD_1LB0LF_0RC1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LA_1LE1RD_1RB0RF_0LC1RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_15 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1RE1LE_1LB0LF_1RC1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LA_1LE1RE_1RB0RF_1LC1RE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_16 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD---_1LE0LE_1RB0LF_1RG0RG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD---_1RE0RE_1LB0RF_1LG0LG_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_17 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RD_0LE0LD_1RF0LF_1RA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LD_0RE0RD_1LF0RF_1LA0RE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_18 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB0RF_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_19 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RA_0LE0LD_1LB0LF_1LD1RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LA_0RE0RD_1RB0RF_1RD1LC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_20 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RF_0LE0LD_1LG1LF_1RC0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LF_0RE0RD_1RG1RF_1LC0LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_21 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RE0LD_---0RE_1LF0LA_0LG1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LE0RD_---0LE_1RF0RA_0RG1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_22 : ~halts (TM_from_str "1RB0RG_1LC---_1LG0LD_1RE0LC_0LF0RA_1LD1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG0RD_1LE0RC_0RF0LA_1RD1LF_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_23 : ~halts (TM_from_str "1RB0RG_1LC0LE_---1RD_0LA1LB_1RF0LF_0RG1LB_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_---1LD_0RA1RB_1LF0RF_0LG1RB_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_921_24 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LA1LD_0LE---_1LF1LB_1LG0LF_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RA1RD_0RE---_1RF1RB_1RG0RF_1LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
