(* CTL7D_5185.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5185) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_00 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD0RA_---1LE_0LA1RF_0LG0RE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD0LA_---1RE_0RA1LF_0RG0LE_0RE1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_01 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD0RF_---1LB_0LB1RD_0RG1RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0RD0LF_---1RB_0RB1LD_0LG1LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5185_02 : ~halts (TM_from_str "1RB0RE_0RC0RG_0RD1RA_1LD1RA_1RC0LF_1LE0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_0LD1LA_1RD1LA_1LC0RF_1RE0RE_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_03 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LD1LB_1RA0LD_1RF1LE_---1RG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RD1RB_1LA0RD_1LF1RE_---1LG_0LD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_04 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LF1LD_1RE0RF_1RA0LE_0LG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_0RF1RD_1LE0LF_1LA0RE_0RG0RB_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LA0LD_0LB1RA_1RF1RG_0RD---_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RA0RD_0RB1LA_1LF1LG_0LD---_0RC1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LA0LD_1LE1RC_1RA0LC_1RB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RA0RD_1RE1LC_1LA0RC_1LB0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_07 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RB1RB_1RF1LE_0LC0LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0LB1LB_1LF1RE_0RC0RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_08 : ~halts (TM_from_str "1RB0RE_1LC1LF_0LE1LD_0LB1LC_1RA0LG_1RD0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0RE1RD_0RB1RC_1LA0RG_1LD0LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_0LB0LA_1RF0LF_0LF0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_0RB0RA_1LF0RF_0RF0LC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_10 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD1LD_1LE0LB_1RF0RG_---1RA_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1RD1RD_1RE0RB_1LF0LG_---1LA_0LD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_11 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LB_0RA0LC_1RF---_1RD1LG_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RD0RB_0LA0RC_1LF---_1LD1RG_1LG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1RA0LF_0RF---_0LA0RD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RC_1LA0RF_0LF---_0RA0LD_1LA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_13 : ~halts (TM_from_str "1RB0RE_1RC0LB_0RD1LE_1RE---_1RF0LG_1RG0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0LD1RE_1LE---_1LF0RG_1LG0LA_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_14 : ~halts (TM_from_str "1RB0RE_1RC1LD_1RD1LE_1LC1RF_0LF0LB_0RA0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1LD1RE_1RC1LF_0RF0RB_0LA0RG_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_15 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD1RB_1LE0RA_1LF0LE_1RD0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD1LB_1RE0LA_1RF0RE_1LD0RD_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_16 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RA0LD_0LE1LC_0RC0LF_1RC1LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1LA0RD_0RE1RC_0LC0RF_1LC1RF_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_17 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LD1RC_1RA0LE_0LC0LG_1RA---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_1RD1LC_1LA0RE_0RC0RG_1LA---_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_18 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RA_1RE1LD_1LA0LG_---1LG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LA_1LE1RD_1RA0RG_---1RG_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_19 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1LE_1LE---_0RB1LF_1LE0LG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1RE_1RE---_0LB1RF_1RE0RG_0RC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_20 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE0LA_1LC1LE_1RG0RG_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE0RA_1RC1RE_1LG0LG_0RG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_21 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD1LA_1RF1LE_1LD---_1LB0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LD1RA_1LF1RE_1RD---_1RB0LG_1LF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5185_22 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA0RD_0RG1RE_1LB1RC_1LF0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LA0LD_0LG1LE_1RB1LC_1RF0LG_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5185_23 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA0RD_0RG1RE_1LB1RC_1LF1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LA0LD_0LG1LE_1RB1LC_1RF1RB_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5185_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LF0LD_1LE0LC_0LC0LE_1RA1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RF0RD_1RE0RC_0RC0RE_1LA1LG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
