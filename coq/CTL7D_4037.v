(* CTL7D_4037.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4037) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_00 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD---_1LD1LE_1LF1RE_0LG0LF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD---_1RD1RE_1RF1LE_0RG0RF_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RE_1RE---_1RF0RB_1LA1RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LE_1LE---_1LF0LB_1RA1LD_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RG_1RE0LF_1LF---_1LC1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LG_1LE0RF_1RF---_1RC1RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_03 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD0LC_1LE1RD_1RE1LF_---1LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD0RC_1RE1LD_1LE1RF_---1RA_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4037_04 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD---_1LE0RG_1LB1LF_1LA0LF_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1LD---_1RE0LG_1RB1RF_1RA0RF_0RA1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4037_05 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0LE_0LE0RF_1LF1RA_0LA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_0LD0RE_0RE0LF_1RF1LA_0RA0LB_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_06 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_---1LE_0LA1LF_0LB1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_---1RE_0RA1RF_0RB1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_07 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LD1LE_---0LF_1LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RD1RE_---0RF_1RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_08 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD---_1LB0RC_1LE0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD---_1RB0LC_1RE0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_09 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1RE_0LF0LE_1RA0RC_1LA0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1LE_0RF0RE_1LA0LC_1RA0RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_10 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_1RD---_1RC1LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_1LD---_1LC1RB_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_11 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RF0LD_1LE1LG_1LC---_0RA1RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RD_0LF0RD_1RE1RG_1RC---_0LA1LG_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_12 : ~halts (TM_from_str "1RB0RA_0LC0LG_0LE1LD_1LE1LE_1RF0LF_1LG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0RE1RD_1RE1RE_1LF0RF_1RG1LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_13 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LB---_1LF1LG_1RG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RE1RD_0RB---_1RF1RG_1LG0RE_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_14 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1RD_0LE0LB_1RA1LF_1LD1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1LD_0RE0RB_1LA1RF_1RD1RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_15 : ~halts (TM_from_str "1RB0RA_0LC0RG_0LD1LD_1RE0LA_1LC0RF_1RD---_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_0RD1RD_1LE0RA_1RC0LF_1LD---_0RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4037_16 : ~halts (TM_from_str "1RB0RA_0LC1LB_0LE1LD_1RD0RE_1RA1LF_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_0RE1RD_1LD0LE_1LA1RF_0RA0RG_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_17 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD1RF_0LE0LD_1RA0LC_0RE0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD1LF_0RE0RD_1LA0RC_0LE0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_18 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LC0RD_1RG0LE_1RF0LD_1LE1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RC0LD_1LG0RE_1LF0RD_1RE1LA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_19 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0LA_0LE0LG_0RF1LF_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0RA_0RE0RG_0LF1RF_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_20 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LC1LE_1LF1LG_0LD0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0RD_1RC1RE_1RF1RG_0RD0RF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4037_21 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LE0RE_1LF1RG_1LB0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0RD_1RE0LE_1RF1LG_1RB0RE_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_22 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RA1LG_0LF0LB_0RD0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1RD0RB_1LA1RG_0RF0RB_0LD0LA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_23 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB1RE_0LC0RF_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA0RD_1RB1LE_0RC0LF_1RC0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4037_24 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD1LB_0LE0RB_1RF0LC_1RG1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RD1RB_0RE0LB_1LF0RC_1LG1LB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
