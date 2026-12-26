(* CTL7D_1301.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1301) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_00 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LC_1LF1LE_0LF1LD_0RB1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0RC_1RF1RE_0RF1RD_0LB1RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_01 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1LB_1LA0LE_1LD0LD_1RC0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1RB_1RA0RE_1RD0RD_1LC0LD_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_02 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1LE_1LA0LC_0RF0LD_1RF0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1RE_1RA0RC_0LF0RD_1LF0LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_03 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RE_1LA0LC_1LB0LB_1LC1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LE_1RA0RC_1RB0RB_1RC1LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_04 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0LA_1RE0RC_0LB1RB_1LE---_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0RA_1LE0LC_0RB1LB_1RE---_0RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_05 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD1LE_0LC---_1LF0LC_1RA0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD1RE_0RC---_1RF0RC_1LA0RE_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_06 : ~halts (TM_from_str "1RB1LG_1RC0RG_0RD0LC_1LE1RA_1LF1LF_1RD1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_0LD0RC_1RE1LA_1RF1RF_1LD1RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_07 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD0RE_0LE1LE_1RF0LD_0RE0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD0LE_0RE1RE_1LF0RD_0LE0LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_08 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD1RB_0RF1LE_0RE1LC_---0RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD1LB_0LF1RE_0LE1RC_---0LA_1LF0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1301_09 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD0LE_0LE0RB_0LF1LC_---0LA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_1LD0RE_0RE0LB_0RF1RC_---0RA_1LB1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_10 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RD_1LC1RE_1RC1LF_---0LA_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LD_1RC1LE_1LC1RF_---0RA_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_11 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RF_0LF0LE_0RD0LD_1LB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LF_0RF0RE_0LD0RD_1RB1LF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_12 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RF_0LF0LE_1LB0LD_1LB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LF_0RF0RE_1RB0RD_1RB1LF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_13 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RF_1LB0LE_---0LD_1LB1RF_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LF_1RB0RE_---0RD_1RB1LF_1RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_14 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1LE1LD_1RF0RB_---0RC_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1RE1RD_1LF0LB_---0LC_0RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_15 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1RF0LC_0RC1RD_---1LB_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1LF0RC_0LC1LD_---1RB_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_16 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1RF0RC_0RC1RD_---1LB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1LF0LC_0LC1LD_---1RB_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_17 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1RF0RC_0RC1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1LF0LC_0LC1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_18 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1RF0RC_1LE1RD_---1LB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1LF0LC_1RE1LD_---1RB_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_19 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1RF0RC_1LE1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1LF0LC_1RE1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_20 : ~halts (TM_from_str "1RB1LG_1RC1LA_1RD0LA_0LE---_1RF1LE_1LB0RE_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1LD0RA_0RE---_1LF1RE_1RB0LE_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_21 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD0RF_1LE1RD_0LD1LF_0LF0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_0LD0LF_1RE1LD_0RD1RF_0RF0RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_22 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD0RF_1LE1RD_1LE1LF_0LF0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_0LD0LF_1RE1LD_1RE1RF_0RF0RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_23 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD1RC_0RE1RA_1LF---_1LE0LA_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_0LD1LC_0LE1LA_1RF---_1RE0RA_0RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1301_24 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD1RC_1LE1RD_1RF1LG_0LB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_0LD1LC_1RE1LD_1LF1RG_0RB0RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
