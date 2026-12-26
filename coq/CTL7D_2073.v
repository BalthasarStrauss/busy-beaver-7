(* CTL7D_2073.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2073) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_00 : ~halts (TM_from_str "1RB1LB_1RC1RB_0RD1LC_1RE1RF_1LF1RA_---1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LB_0LD1RC_1LE1LF_1RF1LA_---1RG_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2073_01 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LD0LC_1RG0RE_1LF1RA_1LC0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_0RD0RC_1LG0LE_1RF1LA_1RC0LD_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_0RA1RF_1RF1RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_0LA1LF_1LF1LG_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_03 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0RF_1RG1LE_---0LF_1RD0LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1LD0LF_1LG1RE_---0RF_1LD0RD_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_04 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD0LB_1RF0RE_1RC1RE_1RG---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RB_1LD0RB_1LF0LE_1LC1LE_1LG---_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_05 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD1RB_1RE0LE_0RF1LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD1LB_1LE0RE_0LF1RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_06 : ~halts (TM_from_str "1RB1LC_0LA1LC_0LD1LC_1RE0LE_0RF0LG_1LA0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RC_0RD1RC_1LE0RE_0LF0RG_1RA0LC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_07 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_0RG1RE_0RF1LF_0LA1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_0LG1LE_0LF1RF_0RA1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RE1LD_---1RF_1LA1RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LE1RD_---1LF_1RA1LG_0LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1LE_0RB1RE_---1RG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1RE_0LB1LE_---1LG_1RG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1LE_0RG1RB_0LA1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1RE_0LG1LB_0RA1LE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1LB_1LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1RB_1RG1LF_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_1LF1LB_---1RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_1RF1RB_---1LG_0LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1LE_0RB1RE_1RF1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1RE_0LB1LE_1LF1LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RE_0RF1RE_1RB1LB_---1RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LE_0LF1LE_1LB1RB_---1LG_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_15 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LF_0RE1RG_1RA0RF_1LC0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB1RF_0LE1LG_1LA0LF_1RC0RA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_16 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LG_1LA1LD_1RF1RB_---0RA_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD0RG_1RA1RD_1LF1LB_---0LA_1LC1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_17 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LA_1RE1LC_0RG1LF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0RA_1LE1RC_0LG1RF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_18 : ~halts (TM_from_str "1RB1LC_0LA1RG_0RD0LE_---1RE_1LF0RB_1LA1LF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LG_0LD0RE_---1LE_1RF0LB_1RA1RF_1LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_19 : ~halts (TM_from_str "1RB1LC_0LB1RC_1LD1RG_0RF0LE_1LD1LF_1LE1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1LC_1RD1LG_0LF0RE_1RD1RF_1RE1LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2073_20 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1LC_0LD1RF_0RG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1RC_0RD1LF_0LG0RB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_21 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RG1LD_0RD0LE_1RA1LF_1LE1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1LG1RD_0LD0RE_1LA1RF_1RE1RC_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2073_22 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LD_0LE0LC_1RF1LA_1RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LD1RD_0RE0RC_1LF1RA_1LG1LF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_23 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RF_1LE0LE_1RF0LD_0RC0RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LF_1RE0RE_1LF0RD_0LC0LG_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2073_24 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0RF_1RE1LG_1LA0LC_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD0LF_1LE1RG_1RA0RC_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
