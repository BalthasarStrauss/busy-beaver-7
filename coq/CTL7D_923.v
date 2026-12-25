(* CTL7D_923.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 923) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_00 : ~halts (TM_from_str "1RB0RG_1RC1LA_1LD1RF_1RA0LE_1LD0LD_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RA_1RD1LF_1LA0RE_1RD0RD_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_01 : ~halts (TM_from_str "1RB0RG_1RC1LC_0RD0RF_1LE0LD_1LB0RB_1RA0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_0LD0LF_1RE0RD_1RB0LB_1LA0LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_923_02 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0RA_1LA0LA_---0LF_1LC1LF_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_0LD0LA_1RA0RA_---0RF_1RC1RF_1LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_03 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_---1LE_1RC1RB_1RB0LB_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_---1RE_1LC1LB_1LB0RB_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_04 : ~halts (TM_from_str "1RB0RG_1RC1RB_1RD0LF_1RE0RC_1LF0RA_1LC0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1LD0RF_1LE0LC_1RF0LA_1RC0RC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_923_05 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD---_1RA1LE_1LF0LD_1RG1LD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD---_1LA1RE_1RF0RD_1LG1RD_1RF1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_06 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD1RB_1RE1LD_1RA0LE_1LA1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_0RD1LB_1LE1RD_1LA0RE_1RA1RC_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_07 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD0LD_1RE1LG_1LF0LB_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1LD0RD_1LE1RG_1RF0RB_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_08 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LG1RD_0RC1LE_---0LF_1RD0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RG1LD_0LC1RE_---0RF_1LD0RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_09 : ~halts (TM_from_str "1RB1LA_0LA1LC_1RG0LD_1RE0LE_0RF1LC_0LC1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1LG0RD_1LE0RE_0LF1RC_0RC1LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_10 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD0RE_1LE---_1RA0LF_1RG0LB_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RD0LE_1RE---_1LA0RF_1LG0RB_1LG1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_11 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1LE1RF_1LF1LE_1RG1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1RE1LF_1RF1RE_1LG1LC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_12 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1RE1RF_0LA1LE_1RG1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1LE1LF_0RA1RE_1LG1LC_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_13 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD1RF_1LB0RE_1LD0LE_1LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD1LF_1RB0LE_1RD0RE_1RA1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_14 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LB_0LF1LC_1RA1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RB_0RF1RC_1LA1LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_15 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LC1LD_0LE0LF_1RE0LA_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RC1RD_0RE0RF_1LE0RA_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_16 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1LG_1LE0LE_0LF0LD_0LG0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1RG_1RE0RE_0RF0RD_0RG0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_17 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RE_1LA0LE_0LG1LF_1RC0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LE_1RA0RE_0RG1RF_1LC0RD_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_18 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_1RE1LF_1LA0LG_---0LC_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_1LE1RF_1RA0RG_---0RC_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_19 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RD_1RC0LE_1LF---_1RA0LG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LD_1LC0RE_1RF---_1LA0RG_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_20 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_0RF0LF_1LG1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_0LF0RF_1RG1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_21 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_0RF1LF_1LG0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_0LF1RF_1RG0RD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_22 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LE_0LA1LF_0LD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RE_0RA1RF_0RD0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_23 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1RE1LF_1LB1LF_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1LE1RF_1RB1RF_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_923_24 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RA_0LE0RG_0LF1LE_1RA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LC_1LD0LA_0RE0LG_0RF1RE_1LA0RD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
