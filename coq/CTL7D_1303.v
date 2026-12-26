(* CTL7D_1303.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1303) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_00 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD0RB_1RE1LE_0LA0RF_---1LC_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD0LB_1LE1RE_0RA0LF_---1RC_0RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_01 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD1RD_0RF0LE_1LA1LC_0RB1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD1LD_0LF0RE_1RA1RC_0LB1LF_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_02 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD1RE_1RF0LC_0RC1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD1LE_1LF0RC_0LC1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1303_03 : ~halts (TM_from_str "1RB1LG_1RC1RB_0LD0RA_1LB1RE_1LE1LF_---1LA_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_0RD0LA_1RB1LE_1RE1RF_---1RA_0RA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_04 : ~halts (TM_from_str "1RB1LG_1RC1RB_0LD1RF_0RE0LE_1LA0LC_1LE0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_0RD1LF_0LE0RE_1RA0RC_1RE0LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_05 : ~halts (TM_from_str "1RB1LG_1RC1RB_0RD0RE_0LE0RC_1RF0LF_0LG---_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_0LD0LE_0RE0LC_1LF0RF_0RG---_0RB1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_06 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0LA_0LF1LE_1RB0RF_0RE0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0RA_0RF1RE_1LB0LF_0LE0RC_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_07 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0RB_0LF0LE_0LA1LC_0RE---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0LB_0RF0RE_0RA1RC_0LE---_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_08 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0RB_1RC0LE_0LF1LC_---1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0LB_1LC0RE_0RF1RC_---1RG_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_09 : ~halts (TM_from_str "1RB1LG_1RC1RC_0RD0RE_1RE0RG_0RF1LA_0LG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_0LD0LE_1LE0LG_0LF1RA_0RG---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_10 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LF_1LE1LD_0LF0LC_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RF_1RE1RD_0RF0RC_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_11 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LF_1LE1LD_0RC0LC_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RF_1RE1RD_0LC0RC_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_12 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LF_1LE1LD_0RF0LC_---1LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RF_1RE1RD_0LF0RC_---1RG_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_13 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LF_1LE1LD_1RF0LC_---0RA_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RF_1RE1RD_1LF0RC_---0LA_0LG1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_14 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LF_1LE1LD_1RF0LC_---0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RF_1RE1RD_1LF0RC_---0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_15 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LF_1LE1LD_1RF0LC_---1LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RF_1RE1RD_1LF0RC_---1RG_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_16 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LG_1LE1LD_1RF0LC_---0RA_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RG_1RE1RD_1LF0RC_---0LA_1LF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_17 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RB_0LF0LE_0RC0LD_1RF1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LB_0RF0RE_0LC0RD_1LF1RA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_18 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RC_0RB0LE_0LA0LF_1RD1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LC_0LB0RE_0RA0RF_1LD1RA_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_19 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD1RA_---1LE_1LF0LB_1RB1LG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD1LA_---1RE_1RF0RB_1LB1RG_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_20 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD1RA_1RF1LE_1LA1LD_---0LB_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD1LA_1LF1RE_1RA1RD_---0RB_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_21 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD1RF_---1LE_1LA0LB_1RB0LG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD1LF_---1RE_1RA0RB_1LB0RG_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_22 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LB---_0RE1RB_1RF0RG_1LA1LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RB---_0LE1LB_1LF0LG_1RA1RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_23 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LB1LC_1LE1RA_---1LF_1LA0RC_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RB1RC_1RE1LA_---1RF_1RA0LC_0RE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1303_24 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LD0RE_1RF0LE_1RF1LE_---1RA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RD0LE_1LF0RE_1LF1RE_---1LA_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
