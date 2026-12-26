(* CTL7D_1614.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1614) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_00 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RD1LC_0LG1LE_1RA0LF_1RA0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0LD1RC_0RG1RE_1LA0RF_1LA0RD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_01 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RE0LD_0RB0RA_1RD1LF_0LG---_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0LE0RD_0LB0LA_1LD1RF_0RG---_0RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_02 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD1RC_1RA0LE_0RF0LB_1LB1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1RD1LC_1LA0RE_0LF0RB_1RB1LG_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_03 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LE0LD_1RA0LG_1RF---_1RD0RC_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1RE0RD_1LA0RG_1LF---_1LD0LC_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_04 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LF1LD_1RA0LB_1LG1RF_1RB0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1RF1RD_1LA0RB_1RG1LF_1LB0LD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_05 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LC0LG_0LE1RF_0RC---_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1LA0RD_1RC0RG_0RE1LF_0LC---_1RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_06 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RC0LD_0LC0LA_0RF0LG_1RA1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1LC0RD_0RC0RA_0LF0RG_1LA1RA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_07 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RC0LD_0LC0LA_0RF0LG_1RA1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1LC0RD_0RC0RA_0LF0RG_1LA1RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_08 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RD1LC_---1RE_1RA0LF_1RA0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1LD1RC_---1LE_1LA0RF_1LA0RG_0RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_---0LD_1LE1LG_1LF0LB_1RA0LE_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_---0RD_1RE1RG_1RF0RB_1LA0RE_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_---0LD_1LE1LG_1LF0LB_1RA0LE_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_---0RD_1RE1RG_1RF0RB_1LA0RE_1RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0LE---_1LA0LG_0RA0RD_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_0RE---_1RA0RG_0LA0LD_0RF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_12 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0LE---_1LA0LG_0RA0RD_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_0RE---_1RA0RG_0LA0LD_0LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_13 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0LE---_1LA0LG_0RA0RD_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_0RE---_1RA0RG_0LA0LD_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_14 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0LE---_1LA0LG_0RA1LA_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_0RE---_1RA0RG_0LA1RA_0LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_15 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0LE---_1LA0LG_0RA1LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_0RE---_1RA0RG_0LA1RA_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_16 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0LE---_1LA0LG_0RA1LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_0RE---_1RA0RG_0LA1RG_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_17 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0LE---_1LA0LG_0RG1LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_0RE---_1RA0RG_0LG1RG_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_18 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_1RE0LC_1LB1RF_0RG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_1LE0RC_1RB1LF_0LG1LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_19 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD0LD_1RE1LE_1RA0LC_0LE0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD0RD_1LE1RE_1LA0RC_0RE0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_20 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD1LB_1RE1LG_1RA0LB_0RD0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD1RB_1LE1RG_1LA0RB_0LD0RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_21 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD1LD_1RE0LC_0RG0LF_1RA1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD1RD_1LE0RC_0LG0RF_1LA1LA_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_22 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD1LD_1RE0LC_0RG1RB_1RA1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD1RD_1LE0RC_0LG1LB_1LA1LA_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1614_23 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD1LD_1RE0LC_0RG1RB_1RA1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD1RD_1LE0RC_0LG1LB_1LA1LA_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1614_24 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LE1LD_0RA0LF_0RG1RF_1RA0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RE1RD_0LA0RF_0LG1LF_1LA0RC_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
