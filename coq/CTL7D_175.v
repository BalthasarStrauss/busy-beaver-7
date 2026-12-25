(* CTL7D_175.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 175) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_00 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD---_1LE0RD_0RA0RF_0LB0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_1RD---_1RE0LD_0LA0LF_0RB0RF_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_01 : ~halts (TM_from_str "1RB1RG_0RC1LF_1RD0LE_1RE1RB_1LC1LB_---0RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_1LD0RE_1LE1LB_1RC1RB_---0LG_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_02 : ~halts (TM_from_str "1RB1RG_0RC1LG_1RD0LE_1RE0LF_1LC1LB_---1RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RG_1LD0RE_1LE0RF_1RC1RB_---1LA_1RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_03 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1RB_0LE0LD_1RA0LF_1LD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1LB_0RE0RD_1LA0RF_1RD0LA_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_04 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1RB_0LE0LD_1RA0LF_1LD0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1LB_0RE0RD_1LA0RF_1RD0LA_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_05 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD0RF_0LE0LA_1RF1LD_1LC1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_0RD0LF_0RE0RA_1LF1RD_1RC1LA_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_06 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RF_1LB0LC_1LC1LE_---0RA_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LF_1RB0RC_1RC1RE_---0LA_0LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_07 : ~halts (TM_from_str "1RB1RG_0RC1RF_0RD0LF_1RE1RC_1LF0LE_0LA1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_0LD0RF_1LE1LC_1RF0RE_0RA1RD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_08 : ~halts (TM_from_str "1RB1RG_0RC1RG_0LC1RD_1LE0LE_1RF0LD_1RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_0RC1LD_1RE0RE_1LF0RD_1LA1LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_09 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RC0RD_1LE---_1LF0RG_1RA0LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LC0LD_1RE---_1RF0LG_1LA0RF_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_10 : ~halts (TM_from_str "1RB1RG_1LC---_0RE1LD_1RE1RF_1LF0LE_0RA1LC_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LE1RD_1LE1LF_1RF0RE_0LA1RC_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_11 : ~halts (TM_from_str "1RB1RG_1LC---_1LC1LD_1LE0LE_1LF0RC_1RA0LD_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RC1RD_1RE0RE_1RF0LC_1LA0RD_0LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_12 : ~halts (TM_from_str "1RB1RG_1LC---_1RF1LD_1RE1LG_1RA0RF_1LC1RE_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LF1RD_1LE1RG_1LA0LF_1RC1LE_1RC0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_13 : ~halts (TM_from_str "1RB1RG_1LC---_1RF1RD_0RA1LE_0RF1LC_1LD0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LF1LD_0LA1RE_0LF1RC_1RD0RF_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_14 : ~halts (TM_from_str "1RB1RG_1LC---_1RG0LD_1RE1LD_0LF1LE_0RC1LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LG0RD_1LE1RD_0RF1RE_0LC1RC_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_15 : ~halts (TM_from_str "1RB1RG_1LC---_1RG0LD_1RE1LD_0LF1LE_0RF1LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LG0RD_1LE1RD_0RF1RE_0LF1RC_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_16 : ~halts (TM_from_str "1RB1RG_1LC---_1RG0LD_1RE1LD_0LF1LE_0RG1LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LG0RD_1LE1RD_0RF1RE_0LG1RC_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_17 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LD0LC_0RE1RF_1RA1RD_1RB0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RD0RC_0LE1LF_1LA1LD_1LB0RB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_18 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LE0RD_1RE1LB_1RF0LD_0RA0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RE0LD_1LE1RB_1LF0RD_0LA0RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_19 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LE0RD_1RE1LB_1RF0LD_0RA1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RE0LD_1LE1RB_1LF0RD_0LA1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_20 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RE0LD_0LC0LG_1RF---_1RA1RG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0LE0RD_0RC0RG_1LF---_1LA1LG_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_21 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RE1LD_0LB1LF_1LA0RF_1RE0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0LE1RD_0RB1RF_1RA0LF_1LE0RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_22 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LE0LD_1LB0LE_1RF0LC_---0RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1RE0RD_1RB0RE_1LF0RC_---0LG_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_175_23 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LF1LD_0RE---_1RC0RF_1LG1RF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RF1RD_0LE---_1LC0LF_1RG1LF_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_24 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_0LE1LA_1LF1LG_1RA0LE_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_0RE1RA_1RF1RG_1LA0RE_0LF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
