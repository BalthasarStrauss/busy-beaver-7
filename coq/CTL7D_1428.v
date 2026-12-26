(* CTL7D_1428.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1428) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_00 : ~halts (TM_from_str "1RB1RC_0LC0LB_0RE1RD_1LB0RG_0RF1RC_1LD1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RB_0LE1LD_1RB0LG_0LF1LC_1RD1LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_01 : ~halts (TM_from_str "1RB1RC_0LC0LD_1LB1RC_1RE1LD_1RF0RA_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RD_1RB1LC_1LE1RD_1LF0LA_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_02 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RF0LD_1LE1LB_1RA0LG_0RA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RD_1LF0RD_1RE1RB_1LA0RG_0LA1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_03 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RA0RD_0RE---_1RF1LB_0RG1RC_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RE_1LA0LD_0LE---_1LF1RB_0LG1LC_1RG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_04 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RF0LD_1RE0LC_1LD1RG_0RA0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RE_1LF0RD_1LE0RC_1RD1LG_0LA0LF_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_05 : ~halts (TM_from_str "1RB1RC_0LC0LF_0RA0RD_1RE---_1LF0LE_0RG0LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RF_0LA0LD_1LE---_1RF0RE_0LG0RG_1RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_06 : ~halts (TM_from_str "1RB1RC_0LC0LF_0RA0RD_1RE---_1LF0LE_1RF0LG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RF_0LA0LD_1LE---_1RF0RE_1LF0RG_1RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_07 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_1RE0RG_0RA1LC_1RE0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RF_1LD1RB_1LE0LG_0LA1RC_1LE0RB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_08 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RD1LB_1RE1RF_0RA0LD_1LC---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RG_1LD1RB_1LE1LF_0LA0RD_1RC---_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_09 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RE0LD_1LC0LC_1RG0RF_1RE---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RG_1LE0RD_1RC0RC_1LG0LF_1LE---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_10 : ~halts (TM_from_str "1RB1RC_0LC0RA_---1RD_1LE0LG_1RD1LF_1RC0LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_---1LD_1RE0RG_1LD1RF_1LC0RE_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_11 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RD1RD_1LE0RG_0LF0LE_1RF1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_0LD1LD_1RE0LG_0RF0RE_1LF1RD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_12 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LE0RD_1LE1LG_0LF1LC_1LA0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RE0LD_1RE1RG_0RF1RC_1RA0LA_0RD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1428_13 : ~halts (TM_from_str "1RB1RC_0LC0RA_1RG1RD_1LE0LG_---0LF_1LG0LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1LG1LD_1RE0RG_---0RF_1RG0RG_1LB1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_14 : ~halts (TM_from_str "1RB1RC_0LC0RC_0RF0RD_1RE---_1LF1RE_1RA0LG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LC_0LF0LD_1LE---_1RF1LE_1LA0RG_0RE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_15 : ~halts (TM_from_str "1RB1RC_0LC0RC_1LD1LC_0LE0LB_0RF0LE_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LC_1RD1RC_0RE0RB_0LF0RE_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_16 : ~halts (TM_from_str "1RB1RC_0LC0RC_1LE0LD_1LB---_0LF1RG_0RG0LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LC_1RE0RD_1RB---_0RF1LG_0LG0RC_0LA0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_17 : ~halts (TM_from_str "1RB1RC_0LC0RC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1428_18 : ~halts (TM_from_str "1RB1RC_0LC0RD_1LD0LB_1RE1LC_1LF1RF_1RG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LD_1RD0RB_1LE1RC_1RF1LF_1LG1LA_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_19 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LG1RD_1LE---_0RF0LF_1RA0LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LE_0RG1LD_1RE---_0LF0RF_1LA0RG_0LA0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_20 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LD1LC_1RB1LF_1RA1LA_---0LG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LE_1RD1RC_1LB1RF_1LA1RA_---0RG_0RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_21 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LF1RD_0LB---_0RB1RA_1LG1RF_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LE_1RF1LD_0RB---_0LB1LA_1RG1LF_0LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_22 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LG1LD_1RE0RA_1RF0RD_1LC---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LE_1RG1RD_1LE0LA_1LF0LD_1RC---_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_23 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RG0LD_1RE0LF_1RA1LF_1RB1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LE_1LG0RD_1LE0RF_1LA1RF_1LB1RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1428_24 : ~halts (TM_from_str "1RB1RC_0LC0RF_---0LD_1LE1LD_0LF1LG_1RA1LA_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_---0RD_1RE1RD_0RF1RG_1LA1RA_0RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
