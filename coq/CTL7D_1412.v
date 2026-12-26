(* CTL7D_1412.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1412) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RB_1LE0LD_1LA1RF_0LG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LB_1RE0RD_1RA1LF_0RG0RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_01 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB1RD_0RG1LE_0LF1RG_0LA1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RB1LD_0LG1RE_0RF1LG_0RA1RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_02 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD1LD_1LE0RE_1RA1RF_1LA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD1RD_1RE0LE_1LA1LF_1RA0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_03 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_0RE1LE_1LF1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_0LE1RE_1RF1RE_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_04 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_0RE1RE_1LF1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_0LE1LE_1RF1RE_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1412_05 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0LG_0RE1RC_1LA0RC_1RG0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD0RG_0LE1LC_1RA0LC_1LG0RA_---0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_06 : ~halts (TM_from_str "1RB1LG_0LB0RC_0RD1LA_0LE0RF_1LF---_1LA0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB0LC_0LD1RA_0RE0LF_1RF---_1RA0RG_1RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_07 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RE0LD_1LC1LD_0RF0RA_1LC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_1LE0RD_1RC1RD_0LF0LA_1RC1LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_08 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1RA_1LE---_1LA1LF_1RA1LE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD1LA_1RE---_1RA1RF_1LA1RE_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_09 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1RF_1LE1LA_1LB1LD_0LA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD1LF_1RE1RA_1RB1RD_0RA0LB_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_10 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0RB_1LE1RF_1LE0LF_0LA0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0LB_1RE1LF_1RE0RF_0RA0LC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_11 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RA_0LE---_1LF0LB_1RA0LC_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LA_0RE---_1RF0RB_1LA0RC_0RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_12 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA0LA_1RE1RC_1RF0LE_1LD---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA0RA_1LE1LC_1LF0RE_1RD---_1RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_13 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD1RC_0LE0LB_0RA0LF_1LE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RD1LC_0RE0RB_0LA0RF_1RE0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_14 : ~halts (TM_from_str "1RB1LG_0RC1LD_0RD0LG_1LD0RE_---1RF_0LF1RA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_0LD0RG_1RD0LE_---1LF_0RF1LA_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_15 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RB1LD_1LE0RF_1LB1RG_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1LB1RD_1RE0LF_1RB1LG_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_16 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LF1LD_1RE1LC_1RA0RE_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RF1RD_1LE1RC_1LA0LE_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_17 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RE1LD_1LC1LE_1RA0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1LE1RD_1RC1RE_1LA0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_18 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE1LD_1LB1LC_1RA0LA_1RA0RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE1RD_1RB1RC_1LA0RA_1LA0LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_19 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LE0RD_0RA1LA_1LF1LA_1RC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RE0LD_0LA1RA_1RF1RA_1LC0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_20 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LB1RD_0RF1LE_0LG1RF_---1RC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RB1LD_0LF1RE_0RG1LF_---1LC_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_21 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LD1LC_1RE1LA_1LF1RB_1LC0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RD1RC_1LE1RA_1RF1LB_1RC0RC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_22 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LF0LD_0LE1LD_0RB1LA_1LA---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RF0RD_0RE1RD_0LB1RA_1RA---_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_23 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LD1LC_1RE---_0RF1LF_1LA0LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1RD1RC_1LE---_0LF1RF_1RA0RE_0RA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1412_24 : ~halts (TM_from_str "1RB1LG_1LC1LC_---0LD_1RE0LE_1RF1LC_1LA0LG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RC_---0RD_1LE0RE_1LF1RC_1RA0RG_1LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
