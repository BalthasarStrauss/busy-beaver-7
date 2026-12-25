(* CTL7D_457.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 457) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_00 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD0RB_1RE1LB_1LA0LB_1LC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD0LB_1LE1RB_1RA0RB_1RC0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_01 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD1RG_1LE1LF_0LA1LE_---0LD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD1LG_1RE1RF_0RA1RE_---0RD_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_02 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0RA_1RE0LB_1LF1LE_---1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0LA_1LE0RB_1RF1RE_---1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_03 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0RA_1RE1RG_1LA---_1LA1LG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0LA_1LE1LG_1RA---_1RA1RG_1LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_04 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0RE_1LE---_0RA0LA_1RA0LB_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0LE_1RE---_0LA0RA_1LA0RB_0RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_05 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0RE_1LE0RC_0RF0LA_0LB1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0LE_1RE0LC_0LF0RA_0RB1RC_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LC0RD_1RE1RG_1LF0RB_1LA0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RC0LD_1LE1LG_1RF0LB_1RA0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LC1LD_0LE0RD_1LF1RG_1LA0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RC1RD_0RE0LD_1RF1LG_1RA0RG_0LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LC1RD_1RE---_1RF0RF_1LA0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RC1LD_1LE---_1LF0LF_1RA0RG_1RB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_1LE1RE_1LF---_1LA0LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LB_1RE1LE_1RF---_1RA0RG_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RD_1RA0LE_1LD1RC_1LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LD_1LA0RE_1RD1LC_1RA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1LC_0LE1LC_1LF1LG_1RG---_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1RC_0RE1RC_1RF1RG_1LG---_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RA_1RC0LE_1LA1LC_1LD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LA_1LC0RE_1RA1RC_1RD1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0LA_0RE1RG_1LF1LE_1LA0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0RA_0LE1LG_1RF1RE_1RA0RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0LG_1RE0RB_1RF---_1LA1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0RG_1LE0LB_1LF---_1RA1RG_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RD_0RE1RG_1LF0LD_1LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LD_0LE1LG_1RF0RD_1RA0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_457_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RG_1LE---_1LB0LC_1LE1LF_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LG_1RE---_1RB0RC_1RE1RF_0LF1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_17 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RG_1LE---_1LB0LC_1LE1RF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LG_1RE---_1RB0RC_1RE1LF_1LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_18 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RG_1RE0RD_0LE1LF_1LA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LG_1LE0LD_0RE1RF_1RA0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1LD_1LE1LA_1LC0LG_1LA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1RD_1RE1RA_1RC0RG_1RA0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RB_0LE1RF_1LF---_1LA1LG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LB_0RE1LF_1RF---_1RA1RG_1RD0LG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_21 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LC1LD_0LG1LE_1RA0LE_0RB1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RC1RD_0RG1RE_1LA0RE_0LB1LF_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_22 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LC_0LG1RE_---1RF_1LA1RD_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0RC_0RG1LE_---1LF_1RA1LD_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LE_1LA0LC_1LD1RF_0RG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0RE_1RA0RC_1RD1LF_0LG1RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_457_24 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LG_---0LE_1LA1LE_1RA0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0RG_---0RE_1RA1RE_1LA0RD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
