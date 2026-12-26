(* CTL7D_1829.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1829) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1829_00 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RD1LD_1LE1LG_0RB0LF_1RA---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0LD1RD_1RE1RG_0LB0RF_1LA---_0RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_01 : ~halts (TM_from_str "1RB1LC_1LC1LD_1LA0LB_0LB1RE_0RG1RF_1LA0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RD_1RA0RB_0RB1LE_0LG1LF_1RA0LE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_02 : ~halts (TM_from_str "1RB1LC_1LC1LF_0RE0LD_0RE0LA_1LB1RE_---0LG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RF_0LE0RD_0LE0RA_1RB1LE_---0RG_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_03 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LG1LD_0RB1LE_---0LF_1RD0LD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RG1RD_0LB1RE_---0RF_1LD0RD_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_04 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_05 : ~halts (TM_from_str "1RB1LC_1RC0RC_0RD0RE_1LD1LA_1RG0LF_0LE1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LC_0LD0LE_1RD1RA_1LG0RF_0RE1RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_06 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0LE_1LA0RE_1LC---_1RG0LE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_0RD0RE_1RA0LE_1RC---_1LG0RE_0LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_07 : ~halts (TM_from_str "1RB1LC_1RC1LB_0RD0LD_1RE0LB_1RF1RA_0RG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_0LD0RD_1LE0RB_1LF1LA_0LG---_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_08 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LB0RG_1RE0LB_---1LF_1RD0LA_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1RB0LG_1LE0RB_---1RF_1LD0RA_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_09 : ~halts (TM_from_str "1RB1LC_1RC1LF_1RD0RF_1LE1RD_0LA1LB_1RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1LD0LF_1RE1LD_0RA1RB_1LG1RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_10 : ~halts (TM_from_str "1RB1LC_1RC1LG_1LD1RD_1RF0LE_1LF0LC_0RB0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RG_1RD1LD_1LF0RE_1RF0RC_0LB0LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_11 : ~halts (TM_from_str "1RB1LD_0LC---_1LE0LD_1LC0LE_0RF0RA_1LA0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RE0RD_1RC0RE_0LF0LA_1RA0LG_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_12 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0LE---_1LB0LC_0RG1LD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1RD_0RE---_1RB0RC_0LG1RD_1RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_13 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RA1LC_0RF1LE_0LD0LA_1RB---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1LA1RC_0LF1RE_0RD0RA_1LB---_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_14 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1LG_1RF0RC_0RA1RC_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD1LE_0RA1RG_1LF0LC_0LA1LC_1LE1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_15 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RE_1RE0RA_1LF0LG_1LC1LF_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LE_1LE0LA_1RF0RG_1RC1RF_0RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_16 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD1LE_1RE0LG_1RF1LC_0LE1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0RD1RE_1LE0RG_1LF1RC_0RE1LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_17 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0LA_1RE1LF_1LA0RB_0LA1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD0RA_1LE1RF_1RA0LB_0RA1RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_18 : ~halts (TM_from_str "1RB1LD_0RC1LA_1LA0RF_0LE1LA_1LF1RF_0LA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RA_1RA0LF_0RE1RA_1RF1LF_0RA1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_19 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD0RC_1LE1LD_1LF---_1LG0LD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD0LC_1RE1RD_1RF---_1RG0RD_1RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1829_20 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD0LC_1LE1RC_0LG0LF_0LA0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD0RC_1RE1LC_0RG0RF_0RA0LA_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_21 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RA1LC_0LG0LE_1RA0LA_---0RE_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LA1RC_0RG0RE_1LA0RA_---0LE_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_22 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LF1RA_0LE1LA_1RF0LF_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RF1LA_0RE1RA_1LF0RF_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_23 : ~halts (TM_from_str "1RB1LD_1LC0RE_0RD0RA_1RE1LG_1LF0RC_1LD0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0LD0LA_1LE1RG_1RF0LC_1RD0RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1829_24 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RE1RA_0LG1LA_1LF0RC_---0RA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LE1LA_0RG1RA_1RF0LC_---0LA_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
