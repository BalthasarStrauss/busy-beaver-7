(* CTL7D_6375.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6375) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_00 : ~halts (TM_from_str "1RB---_0LC0RG_0RF1LD_0LE0LD_0RB1LC_1LA0RA_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LF1RD_0RE0RD_0LB1RC_1RA0LA_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_01 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RE_1RE0LG_1LB0RE_1LD1LE_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LE_1LE0RG_1RB0LE_1RD1RE_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_02 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LF_1LE---_0LE1RA_1LB---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RF_1RE---_0RE1LA_1RB---_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_03 : ~halts (TM_from_str "1RB---_0RC1RC_0RD1RE_1LE0RC_0LF0RA_1LG0RC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD1LE_1RE0LC_0RF0LA_1RG0LC_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1LA_0RF1RE_0LB0RG_0RE0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE1RA_0LF1LE_0RB0LG_0LE0RE_0LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LG1LD_0LE0LD_0RA1LB_0RD1RF_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RG1RD_0RE0RD_0LA1RB_0LD1LF_0LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LD---_0RE0RB_0RF1LC_1LE1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD---_0LE0LB_0LF1RC_1RE1RG_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_07 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RB_1LE1RD_1RG0LF_1LG1LA_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LB_1RE1LD_1LG0RF_1RG1RA_1LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_08 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0LA_1LE1RD_0LC0RF_1LB1RG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0RD0RA_1RE1LD_0RC0LF_1RB1LG_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_09 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_0LC0LE_0RG0LF_1RF1RA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LE_0RC0RE_0LG0RF_1LF1LA_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_10 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0RB_1LE---_0LE0RF_0LG0LG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0LD0LB_1RE---_0RE0LF_0RG0RG_1LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_11 : ~halts (TM_from_str "1RB0LC_1LA1RA_0LD0LA_1RE1LD_0RA1RF_0RG0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_0RD0RA_1LE1RD_0LA1LF_0LG0LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6375_12 : ~halts (TM_from_str "1RB0LC_1LC0LD_0RF1LA_1LE0RD_1LB1LG_0RE1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_0LF1RA_1RE0LD_1RB1RG_0LE1LF_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_13 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LC0LA_1LE1RC_1LF---_1LG1LF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RC0RA_1RE1LC_1RF---_1RG1RF_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD1LD_0LE0LG_0RA1LB_0RA1RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD1RD_0RE0RG_0LA1RB_0LA1LF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_15 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LE0RD_---0RB_0LF0LA_1RA1LG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RE0LD_---0LB_0RF0RA_1LA1RG_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6375_16 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0LF_---0RE_1LF1LA_0RG0LC_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0RA0RF_---0LE_1RF1RA_0LG0RC_1LE1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6375_17 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RD_0LA1LE_0RF1LB_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LD_0RA1RE_0LF1RB_1LG0RE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_18 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RB_1RB0LE_1LG0RF_0LD0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD0LB_1LB0RE_1RG0LF_0RD0RA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_19 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LD_1RE1LG_1LF0LF_0RB1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0RD1RD_1LE1RG_1RF0RF_0LB1RA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_20 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LA0LD_0LB1LG_1LA1RF_0RE---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RA0RD_0RB1RG_1RA1LF_0LE---_0LB0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_21 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_---1LA_0LB1LF_1RB1LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LF_---1RA_0RB1RF_1LB1RG_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_22 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD---_0RE0RD_0RF0LG_1LB1RE_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD---_0LE0LD_0LF0RG_1RB1LE_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6375_23 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RG_1RE1LB_1LD1RA_0LD---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LG_1LE1RB_1RD1LA_0RD---_0LA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6375_24 : ~halts (TM_from_str "1RB0LF_0RC0RF_0RD1RE_1LD0LA_1RE1RA_0RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0LD1LE_1RD0RA_1LE1LA_0LG0RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
