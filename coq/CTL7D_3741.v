(* CTL7D_3741.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3741) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3741_00 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0LD_1LD1LA_1RG1RF_1LE1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0RD_1RD1RA_1LG1LF_1RE1LA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_01 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD1RB_0LE1RG_0RF1LD_0RA---_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1RD1LB_0RE1LG_0LF1RD_0LA---_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_02 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LC0LD_1RE0RB_0LF0RD_---1LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RA_1RC0RD_1LE0LB_0RF0LD_---1RG_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_03 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1RD_0LE0LF_0RF1LE_0LA1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1LD_0RE0RF_0LF1RE_0RA1RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_04 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RD_0LE0LA_1LF1LE_0RB0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LD_0RE0RA_1RF1RE_0LB0RD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_05 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD0RG_1LE1LE_0LF0LE_0RA0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1LD0LG_1RE1RE_0RF0RE_0LA0RD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_06 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD1RA_1LE---_1LF0RB_0LA1LF_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_0LD1LA_1RE---_1RF0LB_0RA1RF_1RF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_07 : ~halts (TM_from_str "1RB0LG_1LC---_0RF1LD_1RE1LF_0LG0RC_1RD0RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_0LF1RD_1LE1RF_0RG0LC_1LD0LA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_08 : ~halts (TM_from_str "1RB0LG_1LC0LF_---0LD_1LE1LD_0RF0LA_0RA1RF_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_---0RD_1RE1RD_0LF0RA_0LA1LF_0RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_09 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LD0LB_0RD1RE_0RF0RC_0LA0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RD0RB_0LD1LE_0LF0LC_0RA0LF_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_10 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE1LD_1RE---_0LG0RF_0LD0RC_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE1RD_1LE---_0RG0LF_0RD0LC_1RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_11 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RD1LA_1LE0LD_1LF0LA_0RE0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0LD1RA_1RE0RD_1RF0RA_0LE0RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LB1RC_1RE---_1RF1RA_1LG0LC_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RB1LC_1LE---_1LF1LA_1RG0RC_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA0LA_1RA1RF_0RA1RB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RA0RA_1LA1LF_0LA1LB_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_1LA1LD_0RB1LA_0RG---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_1RA1RD_0LB1RA_0LG---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3741_15 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LB_0RF0RE_1RF---_0RC0RA_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RB_0LF0LE_1LF---_0LC0LA_1LD1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_16 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LE1RD_0RB1RE_0RF1RA_0RG---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_0RE1LD_0LB1LE_0LF1LA_0LG---_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_17 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LA0LD_1RE1LD_1RF0RB_1RB1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RA0RD_1LE1RD_1LF0LB_1LB1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_18 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RE1LA_1RB0RC_1RF1RD_1RA---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LE1RA_1LB0LC_1LF1LD_1LA---_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_19 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD1LC_0RE1RD_1LF1RA_1RG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD1RC_0LE1LD_1RF1LA_1LG---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3741_20 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RF0LD_0LE0LA_1LC0RF_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LF0RD_0RE0RA_1RC0LF_0LA0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_21 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LG---_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_22 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD0RA_1RE1LG_1RF---_0LD0LC_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD0LA_1LE1RG_1LF---_0RD0RC_1RB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_23 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RF_1LB0LE_---0LD_0RA1RA_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LF_1RB0RE_---0RD_0LA1LA_0LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3741_24 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RG_1LF0LE_---0RD_1LG0LD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LG_1RF0RE_---0LD_1RG0RD_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
