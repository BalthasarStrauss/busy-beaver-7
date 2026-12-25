(* CTL7D_313.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 313) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LA_1LB1RA_0RD0LF_0RB0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RA_1RB1LA_0LD0RF_0LB0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LE_0LE0LG_1RF0RF_1LB0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RE_0RE0RG_1LF0LF_1RB0LA_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_313_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0RE_1RA1RD_0LB---_0RG0RB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0LE_1LA1LD_0RB---_0LG0LB_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LC_0LE0LD_1RE0RB_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RC_0RE0RD_1LE0LB_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_04 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LE_1LE0LG_1LF0LG_1LA0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RE_1RE0RG_1RF0RG_1RA0LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_05 : ~halts (TM_from_str "1RB0LC_1LB0RC_1RE0LD_1LC0LF_1RB1LA_1LA0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LC_1LE0RD_1RC0RF_1LB1RA_1RA0RG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_06 : ~halts (TM_from_str "1RB0LC_1LB1LC_1LD0LA_0LE---_1RF0RG_0RE0RB_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1RD0RA_0RE---_1LF0LG_0LE0LB_0LF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_07 : ~halts (TM_from_str "1RB0LC_1LC0LG_0LD0LC_0RE1LF_1RE0RA_0RC0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_0RD0RC_0LE1RF_1LE0LA_0LC0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_08 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RD1LC_0RG0LE_---1LF_0LG1LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LD1RC_0LG0RE_---1RF_0RG1RD_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_09 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RG0LD_1LE1LA_1LF0LB_1RC---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LG0RD_1RE1RA_1RF0RB_1LC---_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_10 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RG0LD_1LE1RB_0LF0LB_1LA---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LG0RD_1RE1LB_0RF0RB_1RA---_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_11 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LF1LD_1RE1LA_1LC1RE_1RC0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RF1RD_1LE1RA_1RC1LE_1LC0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_12 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LD_1LA1LD_0RG1RF_1RC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1RD_1RA1RD_0LG1LF_1LC0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_13 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LF0LD_1RA1LA_1RD0LE_---1LG_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RF0RD_1LA1RA_1LD0RE_---1RG_0RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RF1LD_1LA1LF_1RA1RB_0RF0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LF1RD_1RA1RF_1LA1LB_0LF0RG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_15 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_0LE1LA_0RC1RB_1RG1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF0RD_0RE1RA_0LC1LB_1LG1RG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_313_16 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1LA0LA_0RB1RG_1LG---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF0RD_1RA0RA_0LB1LG_1RG---_0RD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_313_17 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1LA0LA_0RB1RG_1RG---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF0RD_1RA0RA_0LB1LG_1LG---_0RD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_18 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA1LD_0LE0LF_1LA1LG_0RA1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA1RD_0RE0RF_1RA1RG_0LA1LF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_19 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LC_0LE0LG_1LA0LC_0RB0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RD1RC_0RE0RG_1RA0RC_0LB0LD_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_20 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1LE1LA_1RC1LE_1RG0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1RE1RA_1LC1RE_1LG0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_21 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_0LC1LC_0RA1LG_1RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE1RD_0RC1RC_0LA1RG_1LG0RE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_22 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE0RD_0RA1RC_0LA0LF_1LA---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE0LD_0LA1LC_0RA0RF_1RA---_1RB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_313_23 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RF1LA_0RG0RE_1LB1RB_1LC1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LF1RA_0LG0LE_1RB1LB_1RC1RE_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_313_24 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1LD_1LE0LF_1LA0RE_0LG0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD1RD_1RE0RF_1RA0LE_0RG0RA_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
