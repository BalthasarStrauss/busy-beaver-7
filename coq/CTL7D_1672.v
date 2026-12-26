(* CTL7D_1672.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1672) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1672_00 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RF1LD_1RE1LB_1LF0LD_---0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_1LF1RD_1LE1RB_1RF0RD_---0LG_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_01 : ~halts (TM_from_str "1RB1RE_1LC1LF_0LE0LD_1LE1RB_1RF0LB_0RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0RE0RD_1RE1LB_1LF0RB_0LG0LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1672_02 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA0LD_1LB0LB_1RA0RF_1LG0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA0RD_1RB0RB_1LA0LF_1RG0LC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1672_03 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA1LD_1LB1LC_1LD0RF_1LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA1RD_1RB1RC_1RD0LF_1RG0LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1672_04 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA1LD_1LB1RE_1LD0RF_1LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA1RD_1RB1LE_1RD0LF_1RG0LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_05 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RE0LD_1LC0LD_1RA1RC_---0LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LE0RD_1RC0RD_1LA1LC_---0RG_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_06 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD0LB_0RE0LF_1RE0RA_1LB1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD0RB_0LE0RF_1LE0LA_1RB1LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_07 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD0LB_1RE1LG_1LB0RF_1LB0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD0RB_1LE1RG_1RB0LF_1RB0LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_08 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD0LC_0RE0LC_1RA1RD_---0LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD0RC_0LE0RC_1LA1LD_---0RG_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_09 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD0LC_0RE0LC_1RA1RD_---0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD0RC_0LE0RC_1LA1LD_---0RG_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_10 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD0LC_1LE1LB_0LF0RA_1RG0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD0RC_1RE1RB_0RF0LA_1LG0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_11 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD0RD_0LE1LC_1RF0LB_1LA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD0LD_0RE1RC_1LF0RB_1RA0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_12 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LB_1RA1RA_0RF0RD_0LB0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RB_1LA1LA_0LF0LD_0RB0LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_13 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RD1LA_0RB0RF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LD1RA_0LB0LF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_14 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LD_0LE1LC_1RF0LB_1LA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RD_0RE1RC_1LF0RB_1RA0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_15 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LE0RD_0LC1LB_1RA0LD_0RE0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RE0LD_0RC1RB_1LA0RD_0LE0RG_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_16 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RA0LD_1LB0LB_0RC1RA_---0LG_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LA0RD_1RB0RB_0LC1LA_---0RG_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1672_17 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RA1LD_1LB0LF_0LG0RD_0LA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LA1RD_1RB0RF_0RG0LD_0RA0RG_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_18 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD1LD_0LE1LC_1RF0LB_1LA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LD1RD_0RE1RC_1LF0RB_1RA0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_19 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD1RC_1LE0RA_0RE0LB_0LG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LD1LC_1RE0LA_0LE0RB_0RG0RE_---1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_20 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD1RC_1LE0RA_0RE0LB_1LG0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LD1LC_1RE0LA_0LE0RB_1RG0RE_---1LF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1672_21 : ~halts (TM_from_str "1RB1RE_1LC1LG_---1LD_0RE1RE_1LF1RD_0LA1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_---1RD_0LE1LE_1RF1LD_0RA1RB_0RD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_22 : ~halts (TM_from_str "1RB1RE_1LC1LG_0LD0LC_1RD0RE_1RA0RF_1RE1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_0RD0RC_1LD0LE_1LA0LF_1LE1RA_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1672_23 : ~halts (TM_from_str "1RB1RE_1LC1LG_0RA1LD_0LB1RF_1RF0LC_---1RC_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_0LA1RD_0RB1LF_1LF0RC_---1LC_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1672_24 : ~halts (TM_from_str "1RB1RE_1LC1LG_0RA1LD_1RA0LF_0RE0RD_1LG---_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_0LA1RD_1LA0RF_0LE0LD_1RG---_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
