(* CTL7D_495.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 495) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_00 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RF1LD_0LE---_1LB1LG_0RA0RG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1LF1RD_0RE---_1RB1RG_0LA0LG_0RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_01 : ~halts (TM_from_str "1RB0LG_1LC0RA_---0RD_1RA1RE_0RF0RD_1LG1LB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---0LD_1LA1LE_0LF0LD_1RG1RB_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_02 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LE0LD_0RB0RG_0LF1LC_1LG1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RE0RD_0LB0LG_0RF1RC_1RG1RD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_03 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LE0LD_1LB1LG_1RF---_0RF1RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RE0RD_1RB1RG_1LF---_0LF1LA_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LE1LD_1RE1LC_1RA0LF_---0LD_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RE1RD_1LE1RC_1LA0RF_---0RD_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LE1LD_1RE1LC_1RA0LF_---0LD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RE1RD_1LE1RC_1LA0RF_---0RD_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RD1LB_0RE1RD_1RF1RC_0RG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LD1RB_0LE1LD_1LF1LC_0LG---_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_07 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_1LC1LG_---1RF_1RB1RC_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_1RC1RG_---1LF_1LB1LC_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_495_08 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_1RC0RF_1RG1RA_1LG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_1LC0LF_1LG1LA_1RG---_1RA0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LA1LD_1RE---_0RF1RE_1LC1LA_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RA1RD_1LE---_0LF1LE_1RC1RA_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_10 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0LB_0RE1LG_---0RF_1RG1RF_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD0RB_0LE1RG_---0LF_1LG1LF_1RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0LD_1RD0RB_1LG0LF_---1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0RD_1LD0LB_1RG0RF_---1LB_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF0LD_0LE---_0RB0RA_1LA1RA_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF0RD_0RE---_0LB0LA_1RA1LA_1LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_13 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF0LD_0LE---_0RB1RE_1LA1RA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF0RD_0RE---_0LB1LE_1RA1LA_1LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_14 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF0LD_0LE---_0RB1RE_1LA1RA_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF0RD_0RE---_0LB1LE_1RA1LA_1LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_15 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RB0LD_0LE0LF_1LF1LD_1LC0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LB0RD_0RE0RF_1RF1RD_1RC0LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_16 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RB1LD_1RE---_1LB0RF_0LE1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LB1RD_1LE---_1RB0LF_0RE1LG_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_17 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD0LB_1RF1RE_0RD0RF_0LA---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD0RB_1LF1LE_0LD0LF_0RA---_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_18 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD0LB_1RF1RE_0RD1RB_0LA---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD0RB_1LF1LE_0LD1LB_0RA---_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_495_19 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_0LE1LG_1RA1LF_---0LA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_0RE1RG_1LA1RF_---0RA_1LE0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_20 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LF1LD_1LE0RD_1LA---_0LC1RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RF1RD_1RE0LD_1RA---_0RC1LG_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_495_21 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RC1LD_0LE1LG_1RA1LF_---0LA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0LC1RD_0RE1RG_1LA1RF_---0RA_0RA0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_495_22 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RC1LD_0LE1LG_1RA1LF_---0RD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0LC1RD_0RE1RG_1LA1RF_---0LD_0RA0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_23 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_0LC1LG_0RF1RA_---0LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_0RC1RG_0LF1LA_---0RG_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_495_24 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_0LC1LG_0RF1RA_---1RE_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_0RC1RG_0LF1LA_---1LE_1LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
