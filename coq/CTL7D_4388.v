(* CTL7D_4388.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4388) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_00 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LE0LD_1LA1LF_0RF---_0LA1RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RE0RD_1RA1RF_0LF---_0RA1LG_0LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_01 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RD0LB_1RA0RC_0LF0RG_1LB1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LD0RB_1LA0LC_0RF0LG_1RB1RF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_02 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RD0LB_1RA0RC_0LF1RG_1LB1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LD0RB_1LA0LC_0RF1LG_1RB1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_03 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RA_1LD1LE_0RC1LF_1LG0LF_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LA_1RD1RE_0LC1RF_1RG0RF_0RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_04 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RG_1LE0LF_0LB1LE_1LF1LA_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LG_1RE0RF_0RB1RE_1RF1RA_0LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_05 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0RG_1LF0LE_1LA0LC_0RA---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0LG_1RF0RE_1RA0RC_0LA---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4388_06 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RB_1LE---_0LF1LE_1LB0RG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD0LB_1RE---_0RF1RE_1RB0LG_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_07 : ~halts (TM_from_str "1RB0LB_1RC1LE_0LD0RE_1LG1LB_1RF0RA_1LD0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_0RD0LE_1RG1RB_1LF0LA_1RD0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_08 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD---_0RD0RE_1LB0LF_0LC1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD---_0LD0LE_1RB0RF_0RC1RG_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LC_1LA1LE_1RF0RA_0RG0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RC_1RA1RE_1LF0LA_0LG0LD_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LC_1LA1LE_1RF0RA_1RG0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RC_1RA1RE_1LF0LA_1LG0LD_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_11 : ~halts (TM_from_str "1RB0LC_1LB1RC_0LC1LD_0LG1RE_0RE0RF_1RG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_0RC1RD_0RG1LE_0LE0LF_1LG---_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_12 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LC_1LA1LE_1RF0RA_1RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD1RC_1RA1RE_1LF0LA_1LG0LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_13 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF0LD_0RE0RF_1LB---_1LA1RD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RF0RD_0LE0LF_1RB---_1RA1LD_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_14 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF0LD_0RE0RF_1LB---_1LA1RD_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RF0RD_0LE0LF_1RB---_1RA1LD_0LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_15 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LC1LD_0LE1RF_1LA0LD_0RF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LC_0RC1RD_0RE1LF_1RA0RD_0LF0LG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_16 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD0LB_1RA0RC_0LF1RG_1LB1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LD0RB_1LA0LC_0RF1LG_1RB1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_17 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD0LG_1LE---_1RF1LA_0LG0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_0LD0RG_1RE---_1LF1RA_0RG0LE_1RA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_18 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LG_0RE---_0RF1LE_1LB1LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RG_0LE---_0LF1RE_1RB1RA_1RA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_19 : ~halts (TM_from_str "1RB0LD_0LB1LC_0LD1LG_1RE---_0RE0RF_1LA0LC_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1RC_0RD1RG_1LE---_0LE0LF_1RA0RC_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4388_20 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1LE0RG_1LF0LD_1RB1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1RE0LG_1RF0RD_1LB1RC_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_21 : ~halts (TM_from_str "1RB0LD_1RC0LC_1RD1RG_0LE1LF_1LA1RE_0LF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1LD1LG_0RE1RF_1RA1LE_0RF0LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA1RB_1LA1RE_0LF1RG_1LD1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA1LB_1RA1LE_0RF1LG_1RD1RF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LA1RE_0LF1RG_1LD1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RA1LE_0RF1LG_1RD1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4388_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LC_1LA1RE_0LF0RG_1LD1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0RC_1RA1LE_0RF0LG_1RD1RF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
