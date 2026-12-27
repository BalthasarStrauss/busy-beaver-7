(* CTL7D_3177.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3177) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_00 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD1RA_1LE0LD_1LB1LE_0RG1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD1LA_1RE0RD_1RB1RE_0LG1LA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_01 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD1RA_1RF1LE_1LD0LB_1RG1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_0RD1LA_1LF1RE_1RD0RB_1LG1LE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_02 : ~halts (TM_from_str "1RB1RF_1RC0RE_0LD0LG_1LA1LD_1RA1LA_---1LC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_0RD0RG_1RA1RD_1LA1RA_---1RC_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_03 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB1LA_1LE0RD_0LF---_0LG1RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB1RA_1RE0LD_0RF---_0RG1LA_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_04 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0LE_1RA0LC_1RC1LD_0RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD0RE_1LA0RC_1LC1RD_0LA1LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_05 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RA_1LE0RD_0LF---_1LG0LD_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0LA_1RE0LD_0RF---_1RG0RD_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_06 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD1LA_0RA1RE_1LE0LC_0RG0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD1RA_0LA1LE_1RE0RC_0LG0LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_07 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD1LA_0RA1RE_1LE0LC_1RG0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD1RA_0LA1LE_1RE0RC_1LG0LE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_08 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD---_1LE0RF_1LG1LF_0RG0RE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD---_1RE0LF_1RG1RF_0LG0LE_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_09 : ~halts (TM_from_str "1RB1RG_0LC0LF_0LF1LD_0LE1LC_1RA1RB_---0RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_0RF1RD_0RE1RC_1LA1LB_---0LE_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_10 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_1RE1RF_---0LF_1LG1RA_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_1LE1LF_---0RF_1RG1LA_0RD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_11 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RD1LC_---0LB_1LF0LB_1RA1RF_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RE_1LD1RC_---0RB_1RF0RB_1LA1LF_0RG0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_12 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1LD_1LE0LC_1RF0LD_1RA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1RD1RD_1RE0RC_1LF0RD_1LA0LE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_13 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RC_1LE1RF_1RC1LD_1RD0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1LC_1RE1LF_1LC1RD_1LD0LA_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_14 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1LE_0LE0RE_1RF0LC_0LA1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD1RE_0RE0LE_1LF0RC_0RA1RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_15 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LC0RD_---1LE_1LF0LF_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_1RC0LD_---1RE_1RF0RF_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_16 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD---_1LE1RF_0RA1LF_0LB0RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD---_1RE1LF_0LA1RF_0RB0LG_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_17 : ~halts (TM_from_str "1RB1RG_1LC---_0LD0LC_1RD1LE_1LC1RF_1RE0RA_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD0RC_1LD1RE_1RC1LF_1LE0LA_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_18 : ~halts (TM_from_str "1RB1RG_1LC---_0RE0RD_1RC1LD_1LF0LC_1LG0LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LE0LD_1LC1RD_1RF0RC_1RG0RF_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3177_19 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LD0LC_0RE1LF_1RE0RA_0RA0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0RD0RC_0LE1RF_1LE0LA_0LA0RB_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_20 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RD1LB_1RF1RE_0LC1RC_1RB0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0LD1RB_1LF1LE_0RC1LC_1LB0LA_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3177_21 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RD0LD_1RA0LE_0RF0LA_1RB---_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_0LD0RD_1LA0RE_0LF0RA_1LB---_0RE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_22 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RE0LD_1LC0LB_0LE0RF_1RA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LE0RD_1RC0RB_0RE0LF_1LA0LE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3177_23 : ~halts (TM_from_str "1RB1RG_1LC1LF_---0RD_0LE1LD_1RA0LG_1LD0RA_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_---0LD_0RE1RD_1LA0RG_1RD0LA_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3177_24 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RD1LB_---1RE_0RD1RF_1RA1LD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0LD1RB_---1LE_0LD1LF_1LA1RD_1RC0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
