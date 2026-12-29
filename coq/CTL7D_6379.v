(* CTL7D_6379.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6379) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_00 : ~halts (TM_from_str "1RB---_0LC0RD_0LG1LA_1LE1RF_0RD1LF_1RD1LB_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0RG1RA_1RE1LF_0LD1RF_1LD1RB_1RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_01 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_0RB0LE_1LF1LA_0RE1LB_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_0LB0RE_1RF1RA_0LE1RB_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_02 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LD_0RB1LF_1RC0RG_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LF_0RE0RD_0LB1RF_1LC0LG_1RE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_03 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RG_1LE0LC_1LG1LF_0LF1RB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0LG_1RE0RC_1RG1RF_0RF1LB_1RD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6379_04 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0LF_1RE0RA_1LF1RF_1RC0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD0RF_1LE0LA_1RF1LF_1LC0RG_1RC0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_05 : ~halts (TM_from_str "1RB---_0RC1RF_1LC0LD_1LE0LC_1RB0RG_0LG1RE_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RC0RD_1RE0RC_1LB0LG_0RG1LE_1LF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_06 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LF_1LE0RD_1LF1LC_0RB0LE_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD0RF_1RE0LD_1RF1RC_0LB0RE_1LF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_07 : ~halts (TM_from_str "1RB---_1LC0LA_1RG0LD_0LE0RC_1LF0LB_0RG0LB_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LG0RD_0RE0LC_1RF0RB_0LG0RB_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_08 : ~halts (TM_from_str "1RB---_1LC0LE_0LD0RD_1LE1RD_1RG1LF_0LA1LB_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RD0LD_1RE1LD_1LG1RF_0RA1RB_0LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_09 : ~halts (TM_from_str "1RB---_1LC0RD_0LC1RB_0RE0RB_1LE0RF_0LG0RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC1LB_0LE0LB_1RE0LF_0RG0LG_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RA0LD_1LE0RG_1LF0RA_0LC0LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LA0RD_1RE0LG_1RF0LA_0RC0RE_0LG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_11 : ~halts (TM_from_str "1RB---_1LC1LF_1LD1RC_0LG0RE_1LB1RF_1RE1LD_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RD1LC_0RG0LE_1RB1LF_1LE1RD_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LC0LD_0LB0LE_1RA1RE_1RG1RA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RC0RD_0RB0RE_1LA1LE_1LG1LA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_13 : ~halts (TM_from_str "1RB---_1RC1RB_0RD0RC_1LE0RC_0LF1LA_1LG0RB_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0LD0LC_1RE0LC_0RF1RA_1RG0LB_0RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_14 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD0RA_1LE0LG_0LA1LF_1LB0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD0LA_1RE0RG_0RA1RF_1RB0LF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_15 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF0LD_1LA0LB_1RF---_0RB1LG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF0RD_1RA0RB_1LF---_0LB1RG_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_16 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RC_1LE0LF_0RB0LF_1LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LC_1RE0RF_0LB0RF_1RA0RG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_17 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1RG_1LE0LF_0RB0LF_1LA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1LG_1RE0RF_0LB0RF_1RA1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_18 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LB1LD_1RE---_0LG0RF_1RE0RB_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_1RB1RD_1LE---_0RG0LF_1LE0LB_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_19 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0RB_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0LB_1RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_20 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RG_1LE1LF_---1LF_1LA1RG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0LG_1RE1RF_---1RF_1RA1LG_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_21 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD0RA_1LB0LG_0LC1LF_---0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD0LA_1RB0RG_0RC1RF_---0RG_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6379_22 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0RA_0RE1LG_0RF1RA_1LF0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0LA_0LE1RG_0LF1LA_1RF0RA_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_23 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LF1LD_1LE0RB_1RD1LG_0RF1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0RF1RD_1RE0LB_1LD1RG_0LF1LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6379_24 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LF1LD_0RE1RA_---1RF_1LB0LD_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0RF1RD_0LE1LA_---1LF_1RB0RD_1RF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
