(* CTL7D_1533.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1533) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_00 : ~halts (TM_from_str "1RB1LC_1LA0LA_1RD1RG_---0RE_0RD0RF_1LF1LB_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RA_1LD1LG_---0LE_0LD0LF_1RF1RB_1RB1RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1533_01 : ~halts (TM_from_str "1RB1LC_1LA0LF_1RD1RB_1RE0RE_1LB0RC_---0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_1LD1LB_1LE0LE_1RB0LC_---0RG_1RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_02 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD0LF_0RF1RE_1RB0RC_1LC0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD0RF_0LF1LE_1LB0LC_1RC0LG_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1533_03 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LF_1RA0RE_0RG1LA_1RD0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RF_1LA0LE_0LG1RA_1LD0RA_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0LD1RB_0RF1RD_1LD0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0RD1LB_0LF1LD_1RD0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_05 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD1LE_1RA1LD_0RF0LA_---1LA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD1RE_1LA1RD_0LF0RA_---1RA_0LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1533_06 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0LA_0RE0RE_1LB0RF_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD0RA_0LE0LE_1RB0LF_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_07 : ~halts (TM_from_str "1RB1LC_1LA1LE_0RD1LG_1LA0RE_0LF1LE_1RC0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RE_0LD1RG_1RA0LE_0RF1RE_1LC0RC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LA_1RE0RG_1RF1LE_---0RD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RA_1LE0LG_1LF1RE_---0LD_1LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LF_1RE1LD_0RB1RE_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD1RF_1LE1RD_0LB1LE_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LA_1RG0LB_0RF0RC_0RA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RA_1LG0RB_0LF0LC_0LA0RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_11 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1LB_1LB0LF_1LC0RB_0LG1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD1RB_1RB0RF_1RC0LB_0RG1RC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_12 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LG_0RE1LB_1LB0RF_0RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RG_0LE1RB_1RB0LF_0LA0RE_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_13 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LA_0RE0LD_1RA---_1RD0RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RA_0LE0RD_1LA---_1LD0LG_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_14 : ~halts (TM_from_str "1RB1LC_1LC0LF_1LF1LD_0LE0LA_1LA1RE_---0LG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1RF1RD_0RE0RA_1RA1LE_---0RG_1LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_15 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LA0LD_1RE1LG_1RF0RC_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RA0RD_1LE1RG_1LF0LC_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_16 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LA1RD_1RA0LE_1LG1LF_0LD1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RA1LD_1LA0RE_1RG1RF_0RD1RB_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_17 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RE0LD_1LB1LG_---1RF_1LD1RC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LE0RD_1RB1RG_---1LF_1RD1LC_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_18 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LD0RD_0LE1LD_1RF0LF_0RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RD0LD_0RE1RD_1LF0RF_0LB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_19 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RF1LD_0LE0LG_0RA1LE_1RD1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1LF1RD_0RE0RG_0LA1RE_1LD1LC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_20 : ~halts (TM_from_str "1RB1LC_1LC1LA_1LE0LD_1LE0LG_1RF1LE_1LB0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RA_1RE0RD_1RE0RG_1LF1RE_1RB0LE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_21 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RB0LD_1RE0LC_1LA---_1RD1RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RF_1LB0RD_1LE0RC_1RA---_1LD1LG_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_22 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_23 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1533_24 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LA0LD_1RA0LE_1LF0RG_---1LB_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RA0RD_1LA0RE_1RF0LG_---1RB_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
