(* CTL7D_5709.v — 19 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5709) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_00 : ~halts (TM_from_str "1RB1RF_1LC1LC_0RF1LD_1LE0RG_1LB0LD_---1RA_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0LF1RD_1RE0LG_1RB0RD_---1LA_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5709_01 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RG_1LE0RC_1RA0LF_1LC1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD1LG_1RE0LC_1LA0RF_1RC1RE_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_02 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD1RA_0RG1LE_0LF0RD_0RB0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD1LA_0LG1RE_0RF0LD_0LB0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_03 : ~halts (TM_from_str "1RB1RF_1RC0RF_1RD0LA_1LE0LD_0LA0LD_0RG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1LD0RA_1RE0RD_0RA0RD_0LG---_1RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_04 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0RC_1LG0LB_0RA1RC_1RA---_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD0LC_1RG0RB_0LA1LC_1LA---_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_05 : ~halts (TM_from_str "1RB1RG_0RC1RB_1RD1LE_1LC0RA_1LF0RG_0LG1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_1LD1RE_1RC0LA_1RF0LG_0RG1RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_06 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LD1LC_0RE1RG_0RF1RD_---1RD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RD1RC_0LE1LG_0LF1LD_---1LD_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_07 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RE1LD_1RE0LF_1RA0RE_0RE0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LE1RD_1LE0RF_1LA0LE_0LE0RB_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5709_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LE1LC_1RF0LG_1RA---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RE1RC_1LF0RG_1LA---_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5709_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE1LD_0LB0LD_1RA1RG_1RA1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE1RD_0RB0RD_1LA1LG_1LA1LB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_10 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LE0LD_0RA1LE_1RF0LC_1LD0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RE0RD_0LA1RE_1LF0RC_1RD0LE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_11 : ~halts (TM_from_str "1RB1RG_1LC1RB_0RF1LD_0LE1LE_1LA0LC_0RA0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_0LF1RD_0RE1RE_1RA0RC_0LA0LE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_0LF1LC_1LD0RC_---0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_0RF1RC_1RD0LC_---0RG_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RA_0RC0LE_0LD0LF_1LB0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LA_0LC0RE_0RD0RF_1RB0LA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_14 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RA_0RC0LE_0LD0LF_1LB0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LA_0LC0RE_0RD0RF_1RB0LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_15 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RA_0RC0LE_0LD0LF_1LB1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LA_0LC0RE_0RD0RF_1RB1RD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_16 : ~halts (TM_from_str "1RB1RG_1RC0LG_1RD0RE_1LE1RA_---0LF_1LG1RD_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RG_1LD0LE_1RE1LA_---0RF_1RG1LD_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_17 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0RF_1LE0LD_0LA0LD_1RA1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD0LF_1RE0RD_0RA0RD_1LA1LA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5709_18 : ~halts (TM_from_str "1RB1RG_1RC1LA_1LD1RB_---0LE_1LG1LF_1LG0LD_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RA_1RD1LB_---0RE_1RG1RF_1RG0RD_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
