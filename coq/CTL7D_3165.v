(* CTL7D_3165.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3165) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_00 : ~halts (TM_from_str "1RB1LB_1LC1RD_1RG1LD_0RB1LE_---0LF_1RD0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_1LG1RD_0LB1RE_---0RF_1LD0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_01 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0RA_1RE0RG_0LF1RG_1LB1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD0LA_1LE0LG_0RF1LG_1RB1RF_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_02 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RA_0RE0RB_1RF---_1LB1LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1LD0LA_0LE0LB_1LF---_1RB1RG_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_03 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD0LD_0RG1LE_---0RF_0LC1LF_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD0RD_0LG1RE_---0LF_0RC1RF_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_04 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LB_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RD0LA_0RG1LE_1LA1RF_0RB1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_0LD0RA_0LG1RE_1RA1LF_0LB1RG_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_06 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_1RF0RE_1RB1RC_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_1LF0LE_1LB1LC_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1RE_0RB1RE_1LC1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1LE_0LB1LE_1RC1LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_08 : ~halts (TM_from_str "1RB1LC_0LB1LC_1RD1LG_---1RE_0RF1RD_1RA0RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1RC_1LD1RG_---1LE_0LF1LD_1LA0LG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3165_09 : ~halts (TM_from_str "1RB1LC_0LC---_0RD1RC_1RE1RF_1LF0RE_1RA1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_0LD1LC_1LE1LF_1RF0LE_1LA1RG_1RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_10 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LD1LA_1RE0LG_1RF0RE_0LF1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RD1RA_1LE0RG_1LF0LE_0RF1RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_11 : ~halts (TM_from_str "1RB1LC_0LC1LA_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RA_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_1RE0RC_0RG1LF_1LA0LD_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_1LE0LC_0LG1RF_1RA0RD_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RD_1RE0LG_1LF0RE_1RC1RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LD_1LE0RG_1RF0LE_1LC1LF_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_14 : ~halts (TM_from_str "1RB1LC_0RC1LF_1RD0LD_0RE1LG_1LA1RD_0RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RF_1LD0RD_0LE1RG_1RA1LD_0LA1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_15 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LD_1RA0LE_1RF1LG_0RD---_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RD_1LA0RE_1LF1RG_0LD---_0RF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_16 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LF_0RE0RF_1RF0RC_1RG1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0RF_0LE0LF_1LF0LC_1LG1RA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_17 : ~halts (TM_from_str "1RB1LC_1LA0LA_0LD1LA_1LE0RA_1RF0RC_0LB0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RA_0RD1RA_1RE0LA_1LF0LC_0RB0LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_18 : ~halts (TM_from_str "1RB1LC_1LA0LF_1RD0LF_0RG0RE_1RD0RB_1RG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_1LD0RF_0LG0LE_1LD0LB_1LG0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_19 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD1LB_0LE0LD_1RE0RF_1LA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD1RB_0RE0RD_1LE0LF_1RA1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_20 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_0RB1LF_1RF0LD_0RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_0LB1RF_1LF0RD_0LG0RF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_21 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0LG_1RF1LA_0RD0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0RG_1LF1RA_0LD0RF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_22 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RG1RB_1RF0RA_0RC0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LG1LB_1LF0LA_0LC0RC_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3165_23 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0RE0LG_---1RB_0RC1LF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0LE0RG_---1LB_0LC1RF_1LE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3165_24 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LG_1RE0LD_0LF---_1LG1RF_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0RG_1LE0RD_0RF---_1RG1LF_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
