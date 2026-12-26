(* CTL7D_1958.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1958) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD0LD_1LE1LG_1LF0LB_1LC0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD0RD_1RE1RG_1RF0RB_1RC0RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1LF_0RD0LB_1LG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1RF_0LD0RB_1RG---_1RC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_02 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LB_0RA0RA_0LF0LE_1RB1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RB_0LA0LA_0RF0RE_1LB1RG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_03 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RB0LB_0LE0RC_1LF1RA_---1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1LB0RB_0RE0LC_1RF1LA_---1RG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1958_04 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LD1LC_1RA0LF_---0RF_0LD1RG_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RD1RC_1LA0RF_---0LF_0RD1LG_0LD1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_05 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_0RE0LF_1RF0RG_0RA1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_0LE0RF_1LF0LG_0LA1LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_06 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LE0LD_0LB0LC_1RF0RG_1RE---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RE0RD_0RB0RC_1LF0LG_1LE---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_07 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RA0LD_0LB1LG_0RF1RA_1RF0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LA0RD_0RB1RG_0LF1LA_1LF0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_08 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD0LC_1RA0LG_1LB0LF_1LE0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD0RC_1LA0RG_1RB0RF_1RE0LD_0RF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1958_09 : ~halts (TM_from_str "1RB1RE_1LC1LG_---1RD_0RE1RE_1LF1RD_0LA1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_---1LD_0LE1LE_1RF1LD_0RA1RB_0RD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_10 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RF0LD_0LE0LC_1RC---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LF0RD_0RE0RC_1LC---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_11 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD0LC_0LA0RB_1LF---_0LB0LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LD0RC_0RA0LB_1RF---_0RB0RF_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_12 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1LD_0LF1LE_1LD0RA_0LG0RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD1RD_0RF1RE_1RD0LA_0RG0LE_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_13 : ~halts (TM_from_str "1RB1RE_1RC---_0RD1LF_1LE1RD_0LC0RA_1LC1RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0LD1RF_1RE1LD_0RC0LA_1RC1LG_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_14 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD0RG_0LE1LB_1LF0LD_1RA1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD0LG_0RE1RB_1RF0RD_1LA1LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_15 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD---_0LF1LA_0RG1LF_0RA0LC_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD---_0RF1RA_0LG1RF_0LA0RC_0LF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_16 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RA_0LF1LB_0RC---_0LG0LB_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD1LA_0RF1RB_0LC---_0RG0RB_0LG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_17 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD1LC_1RF0LE_0RC1LD_1RA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD1RC_1LF0RE_0LC1RD_1LA0RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_18 : ~halts (TM_from_str "1RB1RE_1RC1LA_1LD0RG_0LA0LE_0LD1RF_0RC---_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RA_1RD0LG_0RA0RE_0RD1LF_0LC---_0LB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_19 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1LC_1RA0LB_1LG1RF_1RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD1RC_1LA0RB_1RG1LF_1LA0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_20 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RC_1LE0LE_1RA0LD_1LF0RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RD0LC_1RE0RE_1LA0RD_1RF0LG_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_21 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0RD_1LB0LC_1RF1LG_1RA0RE_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE0LD_1RB0RC_1LF1RG_1LA0LE_0RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_22 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0RD_1RC0RF_1LD1LG_0RA0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LE0LD_1LC0LF_1RD1RG_0LA0RG_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_23 : ~halts (TM_from_str "1RB1RF_0LC0RC_0LG1LD_1RE0LG_1LE0LA_1RA---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_0RG1RD_1LE0RG_1RE0RA_1LA---_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1958_24 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE0RD_1LA1LD_1LD---_0RG0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE0LD_1RA1RD_1RD---_0LG0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
