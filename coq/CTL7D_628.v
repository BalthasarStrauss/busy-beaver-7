(* CTL7D_628.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 628) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_00 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD0RB_0LG0LE_1LB1RC_1RF0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RD0LB_0RG0RE_1RB1LC_1LF0LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_01 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD0RG_1LA1LE_0LD1LE_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RD0LG_1RA1RE_0RD1RE_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_02 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD0RG_1RE1RA_1LB1LA_1LE0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RD0LG_1LE1LA_1RB1RA_1RE0RF_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_03 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD1RG_0LB0LE_1RB0RA_---1LD_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RD1LG_0RB0RE_1LB0LA_---1RD_1RE1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_04 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0LD_1RE0LB_1LB0RA_1LG1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1LD0RD_1LE0RB_1RB0LA_1RG1RE_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_05 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LA1LA_1RE0LE_1RF1LG_1LC0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_0RA1RA_1LE0RE_1LF1RG_1RC0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_628_06 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD---_1RE0LB_1RF0RA_1LD1RD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_1LD---_1LE0RB_1LF0LA_1RD1LD_1LA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_07 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LA0LE_1LC0RG_1RF1LC_0RB---_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_0RA0RE_1RC0LG_1LF1RC_0LB---_1LE1LC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_08 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD0LA_1RF1LE_0LG1RF_---0RB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD0RA_1LF1RE_0RG1LF_---0LB_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_09 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD0LC_0RF1LE_1RG1LC_0LB1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD0RC_0LF1RE_1LG1RC_0RB1LE_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_10 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD0RB_0LF0LE_1LG0RD_1LA---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD0LB_0RF0RE_1RG0LD_1RA---_0RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_628_11 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD0RG_0LF0LE_0LD1LC_0RA1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD0LG_0RF0RE_0RD1RC_0LA1RC_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_12 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD1LE_1RA0LC_1LF1LE_1RA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD1RE_1LA0RC_1RF1RE_1LA1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_13 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD1RG_0RE0LE_1LF1LE_0RB0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD1LG_0LE0RE_1RF1RE_0LB0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_14 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1RA0LE_1LD0LD_1RG---_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_1LA0RE_1RD0RD_1LG---_1RA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_15 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD1RF_1RA0LE_1LD0LD_0RG---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD1LF_1LA0RE_1RD0RD_0LG---_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_16 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD1RF_1RA0LE_1LD0LD_0RG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD1LF_1LA0RE_1RD0RD_0LG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_628_17 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD1RG_1RA0LE_1LD0LF_1LE1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD1LG_1LA0RE_1RD0RF_1RE1RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_628_18 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LA0RA_1RF1LE_0LD0LB_0RG0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_1RA0LA_1LF1RE_0RD0RB_0LG0RE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_628_19 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LA0RA_1RF1LE_0LD0LB_0RG1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_1RA0LA_1LF1RE_0RD0RB_0LG1RD_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_628_20 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LA0RA_1RF1LE_0LD0LB_0RG1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_1RA0LA_1LF1RE_0RD0RB_0LG1RE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_628_21 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LA0RA_1RF1LE_0LD0LB_1RG0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_1RA0LA_1LF1RE_0RD0RB_1LG0RD_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_628_22 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LA0RA_1RF1LE_0LD0LB_1RG0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_1RA0LA_1LF1RE_0RD0RB_1LG0RE_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_628_23 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LA0RA_1RF1LE_0LD0LB_1RG1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_1RA0LA_1LF1RE_0RD0RB_1LG1RD_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_628_24 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LA0RA_1RF1LE_0LD0LB_1RG1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_1RA0LA_1LF1RE_0RD0RB_1LG1LE_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
