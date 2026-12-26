(* CTL7D_1663.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1663) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_00 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RB_1LE1LG_1RA0LA_0LD1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LB_1RE1RG_1LA0RA_0RD1RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_01 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD0RF_1RG0LB_1LF0RC_0LA1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD0LF_1LG0RB_1RF0LC_0RA1LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_02 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RC_1LE0LA_0LB0RF_0LG0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LC_1RE0RA_0RB0LF_0RG0RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_03 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0LC_1RE1RA_1LD---_0RD0LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0RC_1LE1LA_1RD---_0LD0RG_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RA_1LE0LD_1RC0LD_1RG---_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD0LA_1RE0RD_1LC0RD_1LG---_0LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_05 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD1LF_0LE0RE_1LG1LC_---0LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD1RF_0RE0LE_1RG1RC_---0RE_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_06 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RA_1LA0LD_1RA0RE_0LG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LA_1RA0RD_1LA0LE_0RG0RA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_07 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RB_---1LE_1LB0LF_1LE0LA_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0LB_---1RE_1RB0RF_1RE0RA_0RA1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_08 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RF_1LE1LD_0LA0LD_1LA0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0LF_1RE1RD_0RA0RD_1RA0RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_09 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RG_1LE0LD_1RF0LD_---0LB_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_0LD0LG_1RE0RD_1LF0RD_---0RB_0RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1663_10 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0LF_0RE1RB_1LF---_1LB1LA_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD0RF_0LE1LB_1RF---_1RB1RA_1RA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_11 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0LF_1RE0RC_1LC1RG_1LC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0RF_1LE0LC_1RC1LG_1RC0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_12 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LF0RE_1LD1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RF0LE_1RD1RE_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_13 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1RA_1LG0RB_1LC0LF_1LE0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1LA_1RG0LB_1RC0RF_1RE0LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_14 : ~halts (TM_from_str "1RB1LG_0LC0LB_1RC0RD_1RE---_1RF1RA_1LE0LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RB_1LC0LD_1LE---_1LF1LA_1RE0RE_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_15 : ~halts (TM_from_str "1RB1LG_0LC0LD_0LA1LD_1RE1LC_1LA0RF_1LA0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_0RA1RD_1LE1RC_1RA0LF_1RA0LD_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1663_16 : ~halts (TM_from_str "1RB1LG_0LC0RE_---1LD_0LE0LA_0LF1RB_1RF1RA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_---1RD_0RE0RA_0RF1LB_1LF1LA_0LF1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_17 : ~halts (TM_from_str "1RB1LG_0LC1RC_1LE0LD_1LC0RA_1LA1LF_---1LE_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LC_1RE0RD_1RC0LA_1RA1RF_---1RE_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_18 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA1LD_1LC1RE_0RB1LF_---0LD_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1RA1RD_1RC1LE_0LB1RF_---0RD_0RF0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_19 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RD1LC_0RE0LE_1RA1LA_0RD0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_1LD1RC_0LE0RE_1LA1RA_0LD0RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_20 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1LE0RF_0LA0LD_1LD0RA_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RA_1RE0LF_0RA0RD_1RD0LA_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_21 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1LE1RA_1LC1LF_1LD1LE_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RA_1RE1LA_1RC1RF_1RD1RE_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_22 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RE_1LE1RF_1LC1LE_1RA1RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LE_1RE1LF_1RC1RE_1LA1LA_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_23 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RE_1LB0LA_---0RF_1RD0RF_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD1LE_1RB0RA_---0LF_1LD0LF_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1663_24 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0RB_1LD1LE_0LA0LF_1LC---_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0LB_1RD1RE_0RA0RF_1RC---_0LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
