(* CTL7D_5269.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5269) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_00 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0LA_1LF1LE_---1LC_0LG1LD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0RA_1RF1RE_---1RC_0RG1RD_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_01 : ~halts (TM_from_str "1RB1LA_0LC0RD_0LD1LC_1LE0LG_1RF---_1RG1RF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LD_0RD1RC_1RE0RG_1LF---_1LG1LF_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5269_02 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0LG_0LA0RD_1RF0RG_---1RA_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD0RG_0RA0LD_1LF0LG_---1LA_0LD0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_03 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LA1RB_1LE0RF_0LB1LC_1RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_0RA1LB_1RE0LF_0RB1RC_1LG1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_04 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LA1RB_1LE0RF_---0LB_0RG1LG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_0RA1LB_1RE0LF_---0RB_0LG1RG_0RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_05 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LE1RA_1RC1LD_---0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0LF_1RE1LA_1LC1RD_---0LG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_06 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA0LC_1RF0RE_1RG1LF_1LB---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA0RC_1LF0LE_1LG1RF_1RB---_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5269_07 : ~halts (TM_from_str "1RB1LA_1RC1LB_1LD1RF_1RE0LE_0RB1LF_0LA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RB_1RD1LF_1LE0RE_0LB1RF_0RA0LG_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RF_1RE0LA_1LE1RD_0RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1LD0LF_1LE0RA_1RE1LD_0LG0LB_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_09 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LA1RD_0LB1LD_0RA1RF_---0RG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1RA1LD_0RB1RD_0LA1LF_---0LG_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_10 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_0RC0RF_0RG0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_0LC0LF_0LG0RE_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_11 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RG_1RE0LF_1LB1LD_0RC0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LG_1LE0RF_1RB1RD_0LC0RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_12 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RA_1LE0LC_1LC0LF_0LE0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_0RA0LA_1RE0RC_1RC0RF_0RE0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_13 : ~halts (TM_from_str "1RB1LC_0LA1RA_1RD1LB_---0RE_0RF1RG_1RG0LA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LA_1LD1RB_---0LE_0LF1LG_1LG0RA_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_14 : ~halts (TM_from_str "1RB1LC_0LA1RA_1RD1LB_---0RE_1RF1RG_1LA0LA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LA_1LD1RB_---0LE_1LF1LG_1RA0RA_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_15 : ~halts (TM_from_str "1RB1LC_0LC---_0RE1LD_1LE0RA_0RF0LA_1RD1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_0LE1RD_1RE0LA_0LF0RA_1LD1LG_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_16 : ~halts (TM_from_str "1RB1LC_0LC1LB_0RF1LD_1LE0LG_0RA1RA_---1RE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_0LF1RD_1RE0RG_0LA1LA_---1LE_1LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5269_17 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1LF_1RE0LG_1RB1RE_0LA0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1RF_1LE0RG_1LB1LE_0RA0LC_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5269_18 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD1RG_1LE1RD_1RA1LF_1LD0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD1LG_1RE1LD_1LA1RF_1RD0RE_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_19 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RA1LD_1LE1LA_1RF1RG_1LG0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1LA1RD_1RE1RA_1LF1LG_1RG0LE_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_20 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1LD_1RE1RA_0LD0LA_---0RG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA1RD_1LE1LA_0RD0RA_---0LG_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_21 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0RB_1LA1RG_0RF1RE_1RB0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD0LB_1RA1LG_0LF1LE_1LB0RA_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_22 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RG0RA_1RE0LF_0LF1RD_1RA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_0LG0LA_1LE0RF_0RF1LD_1LA1RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5269_23 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RG0RA_1RE0LF_1LE1RD_1RA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_0LG0LA_1LE0RF_1RE1LD_1LA1RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5269_24 : ~halts (TM_from_str "1RB1LD_1LC0RF_---1RA_0LA1LE_1RC1RB_1RC1RG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_---1LA_0RA1RE_1LC1LB_1LC1LG_1RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
