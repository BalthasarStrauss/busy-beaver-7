(* CTL7D_5515.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5515) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_00 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LF1RD_0RE0LA_1RC---_0RB0LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1RF1LD_0LE0RA_1LC---_0LB0RG_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5515_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LE1LD_0LB0LD_1RA1LG_1RA1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RE1RD_0RB0RD_1LA1RG_1LA1LB_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_02 : ~halts (TM_from_str "1RB1RE_1LC1LB_---1LD_1RE0LE_1RA0RF_0LG1LF_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_---1RD_1LE0RE_1LA0LF_0RG1RF_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_03 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RE0LD_0LB0RA_1LB1RA_1LG1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LE0RD_0RB0LA_1RB1LA_1RG1LD_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_04 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RA1LD_1LE0LC_1RF1RC_---1RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0LA1RD_1RE0RC_1LF1LC_---1LG_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_05 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RF0LD_0RE1LD_1RA0LB_---0RG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0LF0RD_0LE1RD_1LA0RB_---0LG_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_06 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD1LC_0LC1RA_0RC0LF_0RA1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD1RC_0RC1LA_0LC0RF_0LA1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5515_07 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RC1LA_1LB0RE_0RF---_1LG0RA_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_1LC1RA_1RB0LE_0LF---_1RG0LA_1RD1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_08 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD0RG_0LD1RA_1LE0RA_0RE1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD0LG_0RD1LA_1RE0LA_0LE1RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_09 : ~halts (TM_from_str "1RB1RF_0RC1LD_0RD1RC_1LE0LD_1LB1LF_0RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_0LD1LC_1RE0RD_1RB1RF_0LG0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_10 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RE0LD_1LE1LB_1RA0RG_0LE---_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LE0RD_1RE1RB_1LA0LG_0RE---_1LE1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_11 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RE0LD_0LB0RC_0RA1RE_1RG---_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LE0RD_0RB0LC_0LA1LE_1LG---_0RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_0LE0LC_1RA0LG_1RG---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_0RE0RC_1LA0RG_1LG---_0LD0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_13 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RD0LB_0LC1LE_0LG1RA_1LD0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1LD0RB_0RC1RE_0RG1LA_1RD0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_14 : ~halts (TM_from_str "1RB1RF_1LC1RB_---0LD_0LE1LD_0RE0LF_0RG0LC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_---0RD_0RE1RD_0LE0RF_0LG0RC_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_15 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_0RC1LE_0LF0RD_0RB0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_0LC1RE_0RF0LD_0LB0RG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_16 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RG1LE_0RC0LF_1RB0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1LG1RE_0LC0RF_1LB0RG_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_17 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1LC_1LE0LF_0RF---_0LC0RB_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1RD1RC_1RE0RF_0LF---_0RC0LB_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_18 : ~halts (TM_from_str "1RB1RG_0LC1RA_0RE1LD_1RE0LF_0RB0LD_1RG0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_0LE1RD_1LE0RF_0LB0RD_1LG0RC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5515_19 : ~halts (TM_from_str "1RB1RG_0RC0LE_0LD---_1LB0RG_0RF1LE_1RD0LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_0RD---_1RB0LG_0LF1RE_1LD0RB_1LA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_20 : ~halts (TM_from_str "1RB1RG_0RC1LB_0LD1LF_1RE---_0LF0LC_0RA1LE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_0RD1RF_1LE---_0RF0RC_0LA1RE_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5515_21 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LC0LD_0RA0LE_1LF1LA_1LD0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_1RC0RD_0LA0RE_1RF1RA_1RD0RF_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_22 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RE0LD_0LB0RC_0RA0RF_0LC1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LE0RD_0RB0LC_0LA0LF_0RC1LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_23 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA0RD_---0LE_1LF1LC_0RA0LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LA0LD_---0RE_1RF1RC_0LA0RD_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5515_24 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC1LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
