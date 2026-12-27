(* CTL7D_4289.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4289) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_00 : ~halts (TM_from_str "1RB1RC_1LA0RC_0RA0LD_0LF1RE_1LC1RG_0LE1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_0LA0RD_0RF1LE_1RC1LG_0RE1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_01 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LD_0LE0RF_1RC1LD_---1RG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RD_0RE0LF_1LC1RD_---1LG_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_02 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD1LB_0LA1RD_0LB0LF_1LG0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD1RB_0RA1LD_0RB0RF_1RG0RB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_03 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF0LD_1LE0LC_1RC---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LF0RD_1RE0RC_1LC---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_04 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RF_0LE1LE_1RA0LD_1RG1RF_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LF_0RE1RE_1LA0RD_1LG1LF_0LE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_05 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD0RA_0RF1LE_1LB1LF_1RA0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD0LA_0LF1RE_1RB1RF_1LA0RG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_06 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RF_1RA0LE_1RB0LD_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LF_1LA0RE_1LB0RD_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_07 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_1RB0LD_1RA1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_1LB0RD_1LA1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_08 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RE0LE_1RB0LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LE0RE_1LB0RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_09 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RF_1RA0LE_1RB0LD_0LF0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD1LF_1LA0RE_1LB0RD_0RF0LD_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_10 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RA_0LE0LF_1RF1LC_0RG1LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1LD0LA_0RE0RF_1LF1RC_0LG1RD_1RD1LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_11 : ~halts (TM_from_str "1RB1RD_0RC0RB_0RD0LA_1LE0LA_1LF0LG_1LA---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_0LD0RA_1RE0RA_1RF0RG_1RA---_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_12 : ~halts (TM_from_str "1RB1RD_0RC0RG_1RD0LA_1LE0RF_1LB0LD_1LD1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1LD0RA_1RE0LF_1RB0RD_1RD1LA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_13 : ~halts (TM_from_str "1RB1RD_1LC0LE_---1RA_1LB1RF_0LA1LE_0RC1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_---1LA_1RB1LF_0RA1RE_0LC1LG_0LF1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_14 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RE1LD_0LC1LC_0RF1RA_---1RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LE1RD_0RC1RC_0LF1LA_---1LG_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_15 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA1RA_1LE0RC_1RA0LF_0RG0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LA1LA_1RE0LC_1LA0RF_0LG0RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4289_16 : ~halts (TM_from_str "1RB1RD_1LC1LB_0LD0LB_1LE1RE_1RF1RG_---1RD_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0RD0RB_1RE1LE_1LF1LG_---1LD_1RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_17 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_---0RE_1RF1RE_1RC0LG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_---0LE_1LF1LE_1LC0RG_0LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_18 : ~halts (TM_from_str "1RB1RD_1LC1RB_---1LA_0LG1LE_1LF0LD_0RG1LB_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_---1RA_0RG1RE_1RF0RD_0LG1RB_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_19 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD1LC_1RE1LF_0RA0LA_0LC1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD1RC_1LE1RF_0LA0RA_0RC1LG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_20 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RG_0RE1LE_1LF1RC_1LD1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LG_0LE1RE_1RF1LC_1RD1RG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_21 : ~halts (TM_from_str "1RB1RD_1RC0LC_0LD0RA_1LG1LE_0LA0LF_0LB0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_0RD0LA_1RG1RE_0RA0RF_0RB0RF_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_22 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD1LC_1RG0RE_---1LA_0LB1LB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD1RC_1LG0LE_---1RA_0RB1RB_0LA0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_23 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD1RA_1RE0LD_1RF---_1LB0RB_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD1LA_1LE0RD_1LF---_1RB0LB_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4289_24 : ~halts (TM_from_str "1RB1RD_1RC0RC_1RD0LD_1LE0RA_---0LF_0LA0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_1LD0RD_1RE0LA_---0RF_0RA0RG_1LA0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
