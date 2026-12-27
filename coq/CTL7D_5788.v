(* CTL7D_5788.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5788) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5788_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RF_1LE1RE_1RD0LA_0RB---_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD1LF_1RE1LE_1LD0RA_0LB---_1RG0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LG0LD_1LA1RA_1RB0RF_1LB1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RG0RD_1RA1LA_1LB0LF_1RB1LB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_02 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE1LD_1LE1LG_0RF1RA_---0RB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1LE1RD_1RE1RG_0LF1LA_---0LB_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_03 : ~halts (TM_from_str "1RB0LA_1LC1RB_1RC0RD_1LE0RB_1LF1LG_0RD1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_1LC0LD_1RE0LB_1RF1RG_0LD1RD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_04 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LC1LD_1LE0RB_0RF0LD_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RC1RD_1RE0LB_0LF0RD_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5788_05 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RE0LD_0LC0LB_0RA0RF_1RG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0LE0RD_0RC0RB_0LA0LF_1LG---_0RG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5788_06 : ~halts (TM_from_str "1RB0LA_1RC0RD_0LD0LB_1RF1LE_1RG0LA_0RB---_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_0RD0RB_1LF1RE_1LG0RA_0LB---_1RE1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_07 : ~halts (TM_from_str "1RB0LA_1RC1LE_1RD0RA_0LE---_0RC1LF_1LB0LG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1LD0LA_0RE---_0LC1RF_1RB0RG_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5788_08 : ~halts (TM_from_str "1RB0LB_0LC0LG_0RE1LD_1LB---_1LC0RF_1RE0RA_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RG_0LE1RD_1RB---_1RC0LF_1LE0LA_1RF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_09 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1RD_1LE---_0RB1LF_1LA1LC_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1LD_1RE---_0LB1RF_1RA1RC_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_10 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RG0RD_0RE1LA_1LD1RE_0LG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1LG0LD_0LE1RA_1RD1LE_0RG1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_11 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD0LG_0LE0RD_0RA0LF_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD0RG_0RE0LD_0LA0RF_1RA0RG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_12 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD0LB_1LC1RE_1RD0LA_0LG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_0LD0RB_1RC1LE_1LD0RA_0RG0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_13 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD0RG_0LE0LF_0RA0LC_1LE1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_1RD0LG_0RE0RF_0LA0RC_1RE1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_14 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RE0RD_0RC---_1LF0RF_0LG1RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_0LE0LD_0LC---_1RF0LF_0RG1LG_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_15 : ~halts (TM_from_str "1RB0LB_1LC0RD_---1RD_1RG1LE_1LF0LE_0RB0LA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_---1LD_1LG1RE_1RF0RE_0LB0RA_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_16 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG0LD_0RA0LA_1RF0RB_1LD1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RG0RD_0LA0RA_1LF0LB_1RD1LF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_17 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RC0RD_---0RE_1LF1RE_1RE1LB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1LC0LD_---0LE_1RF1LE_1LE1RB_0RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_18 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LF0RD_1RE1LE_0RC0LA_1LA1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1RF0LD_1LE1RE_0LC0RA_1RA1RD_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_19 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LC1RD_1RE---_0RF1RF_1LF0LA_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0RC1LD_1LE---_0LF1LF_1RF0RA_0LG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_20 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LF_1RE1RD_1LC1RE_0LG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RF_1LE1LD_1RC1LE_0RG1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5788_21 : ~halts (TM_from_str "1RB0LC_0LC0RD_---0RD_1RE1RD_1LF1LB_0LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_---0LD_1LE1LD_1RF1RB_0RA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_22 : ~halts (TM_from_str "1RB0LC_0LC0RG_0RE0LD_1RE0LF_1LF---_0RG1LA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_0LE0RD_1LE0RF_1RF---_0LG1RA_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_23 : ~halts (TM_from_str "1RB0LC_0LC1RD_0RF1LA_1RE---_1LA0LA_1LC1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_0LF1RA_1LE---_1RA0RA_1RC1LG_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5788_24 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LE_1LE0LF_0RB0LF_1LA1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RE_1RE0RF_0LB0RF_1RA1RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
