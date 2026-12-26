(* CTL7D_2165.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2165) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_00 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RF_1LA0LE_0RD0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LF_1RA0RE_0LD0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_01 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD0RB_0RE0LE_0LG1LF_0LA0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD0LB_0LE0RE_0RG1RF_0RA0RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2165_02 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RF_0RE0LG_1LB---_0LD0RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LF_0LE0RG_1RB---_0RD0LB_0RG1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_03 : ~halts (TM_from_str "1RB0LB_1RC1LD_1RD1RF_1LB1RE_0RA1LA_0RG1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1LD1LF_1RB1LE_0LA1RA_0LG1LF_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_04 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD1RF_0RE---_1LE0LA_0RG0LA_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_0LD1LF_0LE---_1RE0RA_0LG0RA_0RA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_05 : ~halts (TM_from_str "1RB0LB_1RC1RA_0LD---_1LE1LD_1RF0LE_1LA0RG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LA_0RD---_1RE1RD_1LF0RE_1RA0LG_1RF0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_06 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RE0LE_1RB0LD_1RA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LE0RE_1LB0RD_1LA1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_07 : ~halts (TM_from_str "1RB0LB_1RC1RC_1LD0LE_---1LE_1LF0RA_0RG0LC_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LC_1RD0RE_---1RE_1RF0LA_0LG0RC_0RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_08 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LA1RA_1LE0LG_1LF1LD_1RD---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0RA1LA_1RE0RG_1RF1RD_1LD---_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_09 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD0LE_0RE0RA_1LA0LA_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1LD0RE_0LE0LA_1RA0RA_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2165_10 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LF1LD_1RE0LA_1LC0RF_0LG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_1RF1RD_1LE0RA_1RC0LF_0RG1LA_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_11 : ~halts (TM_from_str "1RB0LC_0LC1LC_0RE1LD_1LC0LA_1LG0RF_1RE1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RC_0LE1RD_1RC0RA_1RG0LF_1LE1RF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_12 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RG_1LE0LB_0LA1LF_1LC---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LG_1RE0RB_0RA1RF_1RC---_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_13 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1LG_1LA0RB_0RD1RF_0RF1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1RG_1RA0LB_0LD1LF_0LF1LA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_14 : ~halts (TM_from_str "1RB0LC_0RC0LG_0RD0RG_1LD0LE_0LA1RF_1RB---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_0LD0LG_1RD0RE_0RA1LF_1LB---_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_15 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LC1LD_0RE0LF_1RG1RD_1RB1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1RC1RD_0LE0RF_1LG1LD_1LB1RF_---1RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_16 : ~halts (TM_from_str "1RB0LC_0RC1RD_0LD1RG_1LE0LB_---0LF_1RA0LF_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_0RD1LG_1RE0RB_---0RF_1LA0RF_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_17 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RG_1LA0RA_1RD0RF_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LG_1RA0LA_1LD0LF_1LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_18 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LE_1RC0RA_1LF1RF_1RE1LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RE_1LC0LA_1RF1LF_1LE1RG_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_19 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_0LF1RD_1RG1LF_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_0RF1LD_1LG1RF_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_20 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LA_1RE1RG_1RF0RD_1RB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RA_1LE1LG_1LF0LD_1LB1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_21 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LA_1RB1RG_1RF0RA_0RC1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD0RA_1LB1LG_1LF0LA_0LC1LD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_22 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LD_0LE0RG_0LB1LC_0RB0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1RD_0RE0LG_0RB1RC_0LB0LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_23 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE1LG_0RC0RA_1RA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE1RG_0LC0LA_1LA0LE_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2165_24 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_0RE1LE_0LF1LB_1RB0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RG_0LE1RE_0RF1RB_1LB0LA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
