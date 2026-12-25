(* CTL7D_238.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 238) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_00 : ~halts (TM_from_str "1RB0LB_0LC0LG_0LA1LD_1RE1LG_1RE0RF_1RG---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RG_0RA1RD_1LE1RG_1LE0LF_1LG---_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_01 : ~halts (TM_from_str "1RB0LB_0LC0RC_1LD1RC_0LE1RB_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LC_1RD1LC_0RE1LB_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_238_02 : ~halts (TM_from_str "1RB0LB_0LC0RD_0RF0LD_1LE1RD_0LF0RF_0LG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_0LF0RD_1RE1LD_0RF0LF_0RG1RA_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_03 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1LB_0LA1RE_0RF1RC_1LG1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1RA1RB_0RA1LE_0LF1LC_1RG1LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_238_04 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RC0LD_1LE1RD_0LF0RF_1LG1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1LC0RD_1RE1LD_0RF0LF_1RG1RA_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_238_05 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RC0LD_1LE1RD_0LF1RB_0LG1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1LC0RD_1RE1LD_0RF1LB_0RG1RA_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_238_06 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RC0LD_1LE1RD_0LF1RB_0LG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1LC0RD_1RE1LD_0RF1LB_0RG1RA_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_07 : ~halts (TM_from_str "1RB0LB_0LC0RE_---1LD_1LE1LG_1RF0RD_1RA0LD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_---1RD_1RE1RG_1LF0LD_1LA0RD_0RF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LA1LD_1LC1LG_0RF1LC_1RA0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RA1RD_1RC1RG_0LF1RC_1LA0RB_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_09 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF0LD_1LA1RD_1LD0RG_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF0RD_1RA1LD_1RD0LG_1LG0RA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF0RD_1LA1RD_1LD0RC_1RC0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF0LD_1RA1LD_1RD0LC_1LC0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_11 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LE0RD_1RE1RF_1LA0RA_0RC0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RE0LD_1LE1LF_1RA0LA_0LC0RG_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_238_12 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RC1LD_0LE0RE_1LF1LA_1RD---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LC1RD_0RE0LE_1RF1RA_1LD---_1RD1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_238_13 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RE1LD_0LE0RE_0LF1LA_1RC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LE1RD_0RE0LE_0RF1RA_1LC---_1RD1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_238_14 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RE1LD_0LE0RE_1LF1LA_1RD---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LE1RD_0RE0LE_1RF1RA_1LD---_1RD1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_238_15 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RE1LD_0LE1RB_0LF1LA_1RC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LE1RD_0RE1LB_0RF1RA_1LC---_1RD1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_16 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LD1LB_1RE---_0LF1LF_0RA1LE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RD1RB_1LE---_0RF1RF_0LA1RE_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_238_17 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RC1LD_0LE0RE_0LF1LA_0RB---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1LC1RD_0RE0LE_0RF1RA_0LB---_1RD1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_238_18 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RC1LD_0LE0RE_1LF1LA_1RD---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1LC1RD_0RE0LE_1RF1RA_1LD---_1RD1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_238_19 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RC1LD_0LE1RB_0LF1LA_1RC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1LC1RD_0RE1LB_0RF1RA_1LC---_1RD1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_20 : ~halts (TM_from_str "1RB0LB_0LC1LB_0LE0RD_1LA1RD_0RF1LG_1RF0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_0RE0LD_1RA1LD_0LF1RG_1LF0LC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_21 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LD1LC_0RE0LA_1RF1RE_1RG0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1RD1RC_0LE0RA_1LF1LE_1LG0LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_22 : ~halts (TM_from_str "1RB0LB_0LC1LD_1RA1LB_1LA1RE_1RG0RF_1RD1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RD_1LA1RB_1RA1LE_1LG0LF_1LD1RB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_23 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RE0RD_1RC---_1LA1RG_0RA0LA_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_0LE0LD_1LC---_1RA1LG_0LA0RA_1LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_238_24 : ~halts (TM_from_str "1RB0LB_0LC1LG_---0RD_1LE0LF_1RF1RA_1LD0RE_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RG_---0LD_1RE0RF_1LF1LA_1RD0LE_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
