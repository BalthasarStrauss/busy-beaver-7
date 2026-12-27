(* CTL7D_5769.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5769) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_00 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RB_1RG0LE_0RE1LF_0LA0LB_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LB_1LG0RE_0LE1RF_0RA0RB_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5769_01 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RF_1LB1RB_0LF1LD_0RG1RA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LF_1RB1LB_0RF1RD_0LG1LA_1RF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RA_1RD0LE_0RB1LF_0LG0LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LA_1LD0RE_0LB1RF_0RG0RF_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_03 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RA_1RD0LE_0RF1LF_0LG0LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LA_1LD0RE_0LF1RF_0RG0RF_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_04 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RC_1LE0LD_1LF0LG_0RB0LF_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0LD1LC_1RE0RD_1RF0RG_0LB0RF_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_05 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RB_0LF0LE_1LB1LF_1LG0LD_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LB_0RF0RE_1RB1RF_1RG0RD_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_06 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1RC_1LE0LC_0LG0LF_0LE0RA_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD1LC_1RE0RC_0RG0RF_0RE0LA_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_07 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1LC_1RA0LE_0RA1LF_0RB0LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0RD1RC_1LA0RE_0LA1RF_0LB0RG_0RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_08 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RA_0LD0LC_0RF0RF_1LG0RB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LA_0RD0RC_0LF0LF_1RG0LB_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LE_1LA1RC_1LC0LF_0RF0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RE_1RA1LC_1RC0RF_0LF0LG_1RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_10 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0RB_0RE1RG_1RF0LF_1LG1RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_0LD0LB_0LE1LG_1LF0RF_1RG1LA_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_11 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RG_0RC1LE_1LF0LB_0LA1RD_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LG_0LC1RE_1RF0RB_0RA1LD_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_12 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD0RB_0LD0RA_1LF1LG_0LE0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD0LB_0RD0LA_1RF1RG_0RE0RG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5769_13 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RF_1LE1LC_1RD0LA_0RB1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LF_1RE1RC_1LD0RA_0LB1LE_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LB1LD_1LA1LE_0RF---_---1RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RB1RD_1RA1RE_0LF---_---1LG_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_15 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD0LB_1LE0RC_0LF0RG_1RA1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_0LD0RB_1RE0LC_0RF0LG_1LA1RA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_16 : ~halts (TM_from_str "1RB0LB_0LC0LG_---1LD_1LE1LA_0RF1RA_0RD1RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RG_---1RD_1RE1RA_0LF1LA_0LD1LG_1RC1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_17 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RD_0RB1LE_1LA0LG_1LC1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1LD_0LB1RE_1RA0RG_1RC1LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_18 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LA0RD_1LB1RA_1RF---_0LF0RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_1RA0LD_1RB1LA_1LF---_0RF0LG_1LC0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_19 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1LA_0RE1RE_1LC1RD_1LG1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD1RA_0LE1LE_1RC1LD_1RG1LC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_20 : ~halts (TM_from_str "1RB0LB_0RC1RE_1LD0LG_0LE---_0RA0LF_1LG0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LE_1RD0RG_0RE---_0LA0RF_1RG0RC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_21 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LF0RB_0RE1LA_0RC1RE_1LD1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_1RF0LB_0LE1RA_0LC1LE_1RD1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_22 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RE0LD_0LB1LA_0LG0RF_0RD---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0LE0RD_0RB1RA_0RG0LF_0LD---_1LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_23 : ~halts (TM_from_str "1RB0LB_1LC1RB_---1LD_0LE0LG_1RE1RF_1LG0RA_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_---1RD_0RE0RG_1LE1LF_1RG0LA_0LE1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5769_24 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0RC_1RB0LF_0RB1RE_---0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0LC_1LB0RF_0LB1LE_---0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
