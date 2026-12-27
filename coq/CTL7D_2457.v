(* CTL7D_2457.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2457) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2457_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RG0LD_1RA1LE_0LA0LC_0RC---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0LG0RD_1LA1RE_0RA0RC_0LC---_1LB1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LC0LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LC_1RE0LD_0RA1RA_0RG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RC_1LE0RD_0LA1LA_0LG1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_03 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LC_1RE1LD_0RF0LC_1RG0LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0RD1RC_1LE1RD_0LF0RC_1LG0RD_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_04 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0RF_1LE---_0LF0LB_1LB1RG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD0LF_1RE---_0RF0RB_1RB1LG_1RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_05 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RF_1LE0LE_1RB0LD_0RD1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LF_1RE0RE_1LB0RD_0LD1LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_06 : ~halts (TM_from_str "1RB1RF_1RC0RB_0RD0LG_0LE0RG_1LE1LF_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_0LD0RG_0RE0LG_1RE1RF_1LA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_07 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD0RC_0LE1RA_0LB0LF_0LC0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0LD0LC_0RE1LA_0RB0RF_0RC0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_08 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1LC_1RA1RB_1RC0LB_---0RG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1RC_1LA1LB_1LC0RB_---0LG_1LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_09 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD0LC_1LA0LE_1RG1RA_0RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD0RC_1RA0RE_1LG1LA_0LG0LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_10 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0LF_1LE1LD_1RA0LC_---0RG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0RF_1RE1RD_1LA0RC_---0LG_1LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_11 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD1LA_0RA1RE_---0LC_0RD0RG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD1RA_0LA1LE_---0RC_0LD0LG_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_12 : ~halts (TM_from_str "1RB1RG_0LC---_1LF1LD_1LE1RG_1LC1RA_1RD0LC_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RF1RD_1RE1LG_1RC1LA_1LD0RC_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_13 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LE0RD_0RB1RA_1LF1RE_0RB0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RE0LD_0LB1LA_1RF1LE_0LB0RF_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_14 : ~halts (TM_from_str "1RB1RG_0LC1LG_---1LD_1LE1LF_1RD0LB_1RG1LA_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RG_---1RD_1RE1RF_1LD0RB_1LG1RA_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_15 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LD1RB_1LE0LC_1RF0LE_1RA0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_1RD1LB_1RE0RC_1LF0RE_1LA0LE_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_16 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_1LB1LC_0RF0LE_0LC---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LA_1RB1RC_0LF0RE_0RC---_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2457_17 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_0LE0LG_1RE1RF_1LB1RE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_0RE0RG_1LE1LF_1RB1LE_0LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2457_18 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE0RD_---1RC_1LF1RA_1LB1LF_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LE0LD_---1LC_1RF1LA_1RB1RF_0LB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_19 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF0LD_1RA0LC_1RA0RD_0LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LF0RD_1LA0RC_1LA0LD_0RG0LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_20 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RE0LD_1RC0LB_0RA1LF_0LC1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LE0RD_1LC0RB_0LA1RF_0RC1LA_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_21 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0LE0LB_1RF1RA_0RB---_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0RE0RB_1LF1LA_0LB---_1LD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_22 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE0LD_1RA---_0RF0LB_1LG0LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE0RD_1LA---_0LF0RB_1RG0RC_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_23 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD1LD_1LE0LB_0LF0LC_0RA1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD1RD_1RE0RB_0RF0RC_0LA1LB_1RF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2457_24 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LB0LC_0LC0RB_1RA1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RB0RC_0RC0LB_1LA1RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
