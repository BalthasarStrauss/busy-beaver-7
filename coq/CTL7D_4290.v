(* CTL7D_4290.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4290) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA1LC_0LB1LE_---0LF_1LC0LD_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA1RC_0RB1RE_---0RF_1RC0RD_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_01 : ~halts (TM_from_str "1RB1RE_0LC---_0LB1LD_1RA0LF_1LC0RF_1RG1LF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_0RB1RD_1LA0RF_1RC0LF_1LG1RF_0LA0LC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_02 : ~halts (TM_from_str "1RB1RE_0LC0LA_0LD1LC_0RE0RF_1RF---_0RG1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RA_0RD1RC_0LE0LF_1LF---_0LG1LG_1LA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_03 : ~halts (TM_from_str "1RB1RE_0LC0LD_0RE0LD_1LB1LC_1RA1RF_0RG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RD_0LE0RD_1RB1RC_1LA1LF_0LG---_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_04 : ~halts (TM_from_str "1RB1RE_0LC1RB_0LD1LC_1RE0LE_1RF0LG_1LC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LB_0RD1RC_1LE0RE_1LF0RG_1RC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_05 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1LE_0LE1LF_0RA0LC_1LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD1RE_0RE1RF_0LA0RC_1RG0RB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_06 : ~halts (TM_from_str "1RB1RE_0RC1RB_1RD0RE_1LE1RB_---1LF_1LA0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1LD0LE_1RE1LB_---1RF_1RA0RG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_07 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD0RD_1LE0RG_0LF0LE_0RA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD0LD_1RE0LG_0RF0RE_0LA0RD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_08 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1LF_0RA0RG_1RD0LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LA0RD_1RC1RF_0LA0LG_1LD0RG_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_09 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1LE1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1RE1LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_10 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_11 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1RA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1LA0RE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_12 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RE1LD_1LB1LA_1RG0LF_1RF0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0LE1RD_1RB1RA_1LG0RF_1LF0LA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_13 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RE0RD_1LB1LD_0RG0RF_0RA1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LE0LD_1RB1RD_0LG0LF_0LA1LF_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_14 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RA0LD_1LB0LD_0RD1RF_0RC0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_0LA0RD_1RB0RD_0LD1LF_0LC0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4290_15 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1LA1LG_1LF0LB_0LD0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1RA1RG_1RF0RB_0RD0RE_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_16 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LC_1RB1LG_1LA0LF_---1LD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RC_1LB1RG_1RA0RF_---1RD_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_17 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RG1RF_0RC---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LG1LF_0LC---_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_18 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1RD_1RE1LD_1RA0LF_1LD1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA1LD_1LE1RD_1LA0RF_1RD1RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_19 : ~halts (TM_from_str "1RB1RE_1LC1LA_0LD0LB_1RE---_1LE0RF_0RG1RA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0RD0RB_1LE---_1RE0LF_0LG1LA_1RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_20 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_0RA1RF_0RA1RD_0RG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_0LA1LF_0LA1LD_0LG1LE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_21 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LC_0RA0RF_1RF1RG_0RA0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RC_0LA0LF_1LF1LG_0LA0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_22 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RE1LD_0LB1LF_1LC0RA_1LG0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0LE1RD_0RB1RF_1RC0LA_1RG0RC_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4290_23 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA1LF_1LF0RG_0LB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA1RF_1RF0LG_0RB0RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4290_24 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LD_1LE1LC_0RF1RG_---1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RD_1RE1RC_0LF1LG_---1LG_0LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
