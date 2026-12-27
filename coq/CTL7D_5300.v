(* CTL7D_5300.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5300) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5300_00 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA0LF_---0RA_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA0RF_---0LA_------") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_01 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE1RF_1LC1LE_---0RA_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE1LF_1RC1RE_---0LA_------") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_02 : ~halts (TM_from_str "1RB1RB_1LA0LC_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA0RC_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_03 : ~halts (TM_from_str "1RB1RB_1LA1LC_0LC1LD_1LE0LD_1RF---_0RF0RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA1RC_0RC1RD_1RE0RD_1LF---_0LF0LG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_04 : ~halts (TM_from_str "1RB1RB_1LA1LC_1LF0LD_1RE---_0RE0RC_0LF1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA1RC_1RF0RD_1LE---_0LE0LC_0RF1RG_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_05 : ~halts (TM_from_str "1RB1RB_1LC1RE_---1LD_1LE0LA_1RA1LF_0LC0RA_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_---1RD_1RE0RA_1LA1RF_0RC0LA_------") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_06 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD0RE_1LB1LD_0RG1RF_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RD_1LD0LE_1RB1RD_0LG1LF_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_07 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RB_---1LE_1RC0LF_1RG1LC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LB_---1RE_1LC0RF_1LG1RC_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_08 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LA_1RA1LE_1LC0LD_0RG0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RA_1LA1RE_1RC0RD_0LG0LC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_09 : ~halts (TM_from_str "1RB1RC_0LB1LA_0RC0RD_1LE0LG_0LE1LF_1LG0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB1RA_0LC0LD_1RE0RG_0RE1RF_1RG0RF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_10 : ~halts (TM_from_str "1RB1RC_0LC0LG_1LE0RD_1RC0RA_1LF1LC_1RB0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RG_1RE0LD_1LC0LA_1RF1RC_1LB0RB_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_11 : ~halts (TM_from_str "1RB1RC_1LA---_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_12 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RG1LD_1RF0LE_1LF---_0LC0LF_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_1LG1RD_1LF0RE_1RF---_0RC0RF_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_13 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RF1RD_1LB0RA_1LF0LF_1RD0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0LF1LD_1RB0LA_1RF0RF_1LD0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_14 : ~halts (TM_from_str "1RB1RC_1LB1RA_1LD0LF_0LD1LE_1LF0LE_1RG---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1LA_1RD0RF_0RD1RE_1RF0RE_1LG---_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_15 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LB0LD_1LE1LG_1RB1LF_0LA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RB0RD_1RE1RG_1LB1RF_0RA0LB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5300_16 : ~halts (TM_from_str "1RB1RD_1LB1RC_---0RD_1LE1RA_1RF0LG_1LA0LA_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1LC_---0LD_1RE1LA_1LF0RG_1RA0RA_1RG1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5300_17 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RF1RA_1LE0RG_---0LF_1LB1RC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0LF1LA_1RE0LG_---0RF_1RB1LC_1RF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_18 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_0RE1RG_1LB1LF_0RG---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LA1RD_0LE1LG_1RB1RF_0LG---_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5300_19 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LB_1RE0RA_0RA1RF_0RG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RB_1LE0LA_0LA1LF_0LG1LE_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5300_20 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LB_1RE0RA_1LA1RF_0RG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RB_1LE0LA_1RA1LF_0LG1LE_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5300_21 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0LB_1LE0LF_0RA1RF_0RE1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD0RB_1RE0RF_0LA1LF_0LE1LE_1RC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_22 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA0RA_0RG1LE_0LF0LD_1RB0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA0LA_0LG1RE_0RF0RD_1LB0RF_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_23 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0RF_0LG1LE_0LA0LD_1RB---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0LF_0RG1RE_0RA0RD_1LB---_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5300_24 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD0RD_0LA0LG_1LF1LE_---1LD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RD0LD_0RA0RG_1RF1RE_---1RD_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
