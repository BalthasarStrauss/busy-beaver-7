(* CTL7D_4071.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4071) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_00 : ~halts (TM_from_str "1RB0LB_1RC0LA_1LB0RD_1RE0RF_1LE1RF_1RC0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1RB0LD_1LE0LF_1RE1LF_1LC0RG_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_01 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0RF_1RD1LE_1LD0RC_1RA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD0LF_1LD1RE_1RD0LC_1LA1RG_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_02 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LG_0LA0LE_1LC0RF_0RB1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0RG_0RA0RE_1RC0LF_0LB1RD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_03 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0RE_0LA1LD_0RF0RD_0RG---_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0LE_0RA1RD_0LF0LD_0LG---_0RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_04 : ~halts (TM_from_str "1RB0LB_1RC1RD_1RD---_0RE1LA_1RF1RA_1LG0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1LD---_0LE1RA_1LF1LA_1RG0RG_1RD1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_05 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD1LG_1LC1LA_1LF0RC_---1LD_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_0LD1RG_1RC1RA_1RF0LC_---1RD_0RF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_06 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LC_1RE0RF_0RB0RE_---1RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RG_1LD1RC_1LE0LF_0LB0LE_---1LG_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_07 : ~halts (TM_from_str "1RB0LC_0LA0RA_1RA1LD_1RE0RF_0LC1LE_---1RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LA_1LA1RD_1LE0LF_0RC1RE_---1LG_0LD0RG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_08 : ~halts (TM_from_str "1RB0LC_0LA1RE_1RD1LA_0RE1RF_1LC1RG_1LC---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1LD1RA_0LE1LF_1RC1LG_1RC---_1LC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4071_09 : ~halts (TM_from_str "1RB0LC_0LC0LE_1LG1RD_0RE---_1LF0RA_1LB0LB_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RE_1RG1LD_0LE---_1RF0LA_1RB0RB_0RA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_10 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LF1LD_1RE1LA_1LC1RE_1LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1RF1RD_1LE1RA_1RC1LE_1RA1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_11 : ~halts (TM_from_str "1RB0LC_0LC1RE_1RB1LD_0LE0LA_0RA1RF_1LA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1LB1RD_0RE0RA_0LA1LF_1RA1LG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_12 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0RG_0RE1LA_1LF0LB_1LC1RG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0LG_0LE1RA_1RF0RB_1RC1LG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_13 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD1RF_1RE0RG_0LC---_0LG1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_1LD1LF_1LE0LG_0RC---_0RG1LA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_14 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1RB_0LE---_1RG0LF_1LE0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1LB_0RE---_1LG0RF_1RE0RE_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_15 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LG_1LA1LD_1RF0RD_1LC---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0RG_1RA1RD_1LF0LD_1RC---_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_16 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LG_1LA0RG_0RF1LE_---1RA_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RG_1RA0LG_0LF1RE_---1LA_0RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4071_17 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD1LE_1LB1LG_1RE1RF_---0RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RC_1RD1RE_1RB1RG_1LE1LF_---0LA_1RB0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_18 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LC_1LA1RE_0LE1RF_0RG1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RC_1RA1LE_0RE1LF_0LG1RG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4071_19 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LC_1RE0RD_0LC0RF_0RG1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RC_1LE0LD_0RC0LF_0LG1LA_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_20 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LE_1LC1RG_1LC1LF_1RA0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RE_1RC1LG_1RC1RF_1LA0LD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_21 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LF_0RE1RG_1RF0LA_1RC0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RF_0LE1LG_1LF0RA_1LC0LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_22 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0LA_1LD0LE_0LF1RA_1RB1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1LD0RA_1RD0RE_0RF1LA_1LB1LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_23 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1LG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1RG---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4071_24 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD0LA_1RE0RA_1LA1RF_0RG---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD0RA_1LE0LA_1RA1LF_0LG---_0LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
