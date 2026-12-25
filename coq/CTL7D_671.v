(* CTL7D_671.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 671) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_00 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RB0RD_1RE---_0RF1RG_1LG1RC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LB0LD_1LE---_0LF1LG_1RG1LC_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RA1LA_1RE---_1LF0RB_0LA1RC_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1LA1RA_1LE---_1RF0LB_0RA1LC_1RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_02 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RF1LD_0LE---_1RF0LC_1LA0RA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1LF1RD_0RE---_1LF0RC_1RA0LA_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_03 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_0RF0LE_---1RF_1LA0RB_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LD1RC_0LF0RE_---1LF_1RA0LB_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_04 : ~halts (TM_from_str "1RB0LG_0LC1RG_---0LD_1LE1LD_0RF1RA_1LB1LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LG_---0RD_1RE1RD_0LF1LA_1RB1RA_1LE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_05 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RB_1LE1LA_0LF1LD_1RA---_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LB_1RE1RA_0RF1RD_1LA---_1LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_06 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD0LC_1RE0RD_1LF0LA_0LC0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_0LD0RC_1LE0LD_1RF0RA_0RC0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_07 : ~halts (TM_from_str "1RB0LG_0RC1LB_0LC1RD_0RE0RA_1LF---_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_0RC1LD_0LE0LA_1RF---_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_08 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD0LC_1RE---_1LF1RF_0RA1LA_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1LD0RC_1LE---_1RF1LF_0LA1RA_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_09 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD1RF_1LE0RD_0LA0LD_0RB0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1LD1LF_1RE0LD_0RA0RD_0LB0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_10 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD1LE_1LB0RB_0LF---_1LF0LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD1RE_1RB0LB_0RF---_1RF0RA_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_11 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD1RD_1LE---_1LG1RF_1RG1RB_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD1LD_1RE---_1RG1LF_1LG1LB_1LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_671_12 : ~halts (TM_from_str "1RB0LG_1LB1RC_---0RD_0RB1RE_1RF1RD_1LA0LA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_---0LD_0LB1LE_1LF1LD_1RA0RA_1RF1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_13 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0LD_1RE1LE_1RF1RC_1RA0RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LD0RD_1LE1RE_1LF1LC_1LA0LC_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_14 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RB1LD_0LE0LB_0RA1LA_1LC1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1LB1RD_0RE0RB_0LA1RA_1RC1LE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_15 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LB_1RE0RC_1RB1LA_1LD1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RB_1LE0LC_1LB1RA_1RD1RB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_16 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA0LF_1RF1LE_0LC1RB_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RA0RF_1LF1RE_0RC1LB_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_17 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_1RA0RE_1RF---_0RG0RF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_1LA0LE_1LF---_0LG0LF_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_18 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE0LD_1LE1LC_1LA0LE_1RB0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LE0RD_1RE1RC_1RA0RE_1LB0LC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_19 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA1RF_1RF0RF_0RA0LC_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---0RD_1RA1LF_1LF0LF_0LA0RC_1LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_20 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_0LE0RC_1RF0LA_0RB0RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_0RE0LC_1LF0RA_0LB0LA_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_21 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RA_0RF1LE_1LB1LF_0RF0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD0LA_0LF1RE_1RB1RF_0LF0RA_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_22 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_1LF0LE_1LC0LC_0LA---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_1RF0RE_1RC0RC_0RA---_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_23 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RA_1RE1LD_1RF0LC_1LB---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LA_1LE1RD_1LF0RC_1RB---_1RA0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_671_24 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1RC0LE_---1LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1LC0RE_---1RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
