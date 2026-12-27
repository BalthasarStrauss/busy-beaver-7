(* CTL7D_5278.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5278) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_00 : ~halts (TM_from_str "1RB0LD_1LC---_0RE0RA_0RE0LG_1RF1LF_1LG1RC_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0LE0LA_0LE0RG_1LF1RF_1RG1LC_0RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_01 : ~halts (TM_from_str "1RB0LD_1LC---_1LD0LC_1RE0LA_0RB0RF_0RG0RC_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1RD0RC_1LE0RA_0LB0LF_0LG0LC_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA1LD_0LE---_1RC1LB_1RG0RC_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA1RD_0RE---_1LC1RB_1LG0LC_0RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5278_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF1LD_0RE0RF_1RA0LC_1RD1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF1RD_0LE0LF_1LA0RC_1LD1RG_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_04 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0RF_1RE1LE_0LF0RA_1RG1LC_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0RA0LF_1LE1RE_0RF0LA_1LG1RC_1LC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_05 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB0RF_1RG0LE_1LB1LE_0RB0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RD_1RB0LF_1LG0RE_1RB1RE_0LB0LD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5278_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LC_0RF0LE_1RD1LA_1LB0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0RC_0LF0RE_1LD1RA_1RB0LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_0LF0LE_0LB0LF_1LA1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_0RF0RE_0RB0RF_1RA1LF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_08 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LD0RG_1LE1LD_1LA0LE_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_0RD0LG_1RE1RD_1RA0RE_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_09 : ~halts (TM_from_str "1RB0LE_0LC0LE_1RD1RC_1LA1RF_1RC0LB_0RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RE_1LD1LC_1RA1LF_1LC0RB_0LF1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LA_1LE1RA_0LB0LF_1LD1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RA_1RE1LA_0RB0RF_1RD1RC_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0RG_1LE1RE_1LF1LE_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0LG_1RE1LE_1RF1RE_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5278_12 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD---_0RE1RG_1LF0RG_0LG1LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD---_0LE1LG_1RF0LG_0RG1RE_0LA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_13 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RB1RD_1LA1RA_1LF1LG_0LC0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_1LB1LD_1RA1LA_1RF1RG_0RC0RF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RG_0LD0LF_0LC0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LG_0RD0RF_0RC0LD_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_15 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RF1LD_0RA0LA_0LC---_1RA0LF_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LF1RD_0LA0RA_0RC---_1LA0RF_0RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5278_16 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD0LC_0RA0LB_1RD0RG_0RE---_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD0RC_0LA0RB_1LD0LG_0LE---_0RA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5278_17 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD0RA_1LE0RG_1LA1LD_0RB1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD0LA_1RE0LG_1RA1RD_0LB1RB_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_18 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD0RA_1LE1LD_1LB1LF_0LA0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1LD0LA_1RE1RD_1RB1RF_0RA0RC_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_19 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RF_0RA1LA_0LD0LA_0LD1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD0LF_0LA1RA_0RD0RA_0RD1LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_20 : ~halts (TM_from_str "1RB0LF_0LC1LD_1RE0RD_1RC0LD_1LA0RG_1RA1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_1LE0LD_1LC0RD_1RA0LG_1LA1RA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_21 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RG_1RE1RA_1LF0LE_0RD1LD_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD0LG_1LE1LA_1RF0RE_0LD1RD_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5278_22 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD0RG_1RE0LA_1LF0RA_1RA1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD0LG_1LE0RA_1RF0LA_1LA1RA_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5278_23 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0LE_1RE1RB_1LA1LG_1LB---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0RE_1LE1LB_1RA1RG_1RB---_1LD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5278_24 : ~halts (TM_from_str "1RB0LF_0RC1LB_0RD0RB_1RE0LA_1LF0LG_1LD0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_0LD0LB_1LE0RA_1RF0RG_1RD0RE_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
