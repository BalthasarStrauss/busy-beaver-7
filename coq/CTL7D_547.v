(* CTL7D_547.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 547) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RB_1LA0LA_1RC0LA_0RG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1LB_1RA0RA_1LC0RA_0LG0LC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0RE1RA_1LC0LF_1LA1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1LA_0LE1LA_1RC0RF_1RA1LB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_02 : ~halts (TM_from_str "1RB0LE_1LB0RC_---1LD_0LE0RE_1RF0LF_1RG1LA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_---1RD_0RE0LE_1LF0RF_1LG1RA_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_03 : ~halts (TM_from_str "1RB0LE_1LC---_1RG1RD_0RF1LA_1RD0LD_1LC1RD_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LG1LD_0LF1RA_1LD0RD_1RC1LD_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_04 : ~halts (TM_from_str "1RB0LE_1LC0LB_0RD1LA_1LE1RD_0RG0LF_1RC1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_0LD1RA_1RE1LD_0LG0RF_1LC1LB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_05 : ~halts (TM_from_str "1RB0LE_1LC0LG_1LD0RC_0LE0RE_1RF0LF_0RB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1RD0LC_0RE0LE_1LF0RF_0LB1RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_547_06 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD1LA_0RB1RE_1RF0LE_1RB1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LD1RA_0LB1LE_1LF0RE_1LB1LG_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RC_1RC0RC_0LF---_0LG1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0LC_1LC0LC_0RF---_0RG1RG_0RB0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD0LD_1RA0LC_0RF0RG_0LC0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD0RD_1LA0RC_0LF0LG_0RC0RD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RG1LD_1LE1RE_1LA0LC_0RC1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0LG1RD_1RE1LE_1RA0RC_0LC1LA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA1RC_1RD---_1LB1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA1LC_1LD---_1RB1LG_1LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_---1LD_1RE0RA_0LB0RF_0RA1RD_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_---1RD_1LE0LA_0RB0LF_0LA1LD_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_12 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD0RC_0LE1LB_1LF1LD_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RD0LC_0RE1RB_1RF1RD_0LB1RG_---0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_547_13 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RB0LD_1LA1RC_0LC1LF_1LG1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_0LB0RD_1RA1LC_0RC1RF_1RG1RC_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_14 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1LD_1LE0RE_0RA1LF_0LG0LB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_---1RD_1RE0LE_0LA1RF_0RG0RB_1LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_15 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LA1LD_0LC1LF_0LF0RA_1LG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RA1RD_0RC1RF_0RF0LA_1RG0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_16 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RG1LD_1LE0LA_0RA1LF_0LC0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1LG1RD_1RE0RA_0LA1RF_0RC0RB_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_17 : ~halts (TM_from_str "1RB0LE_1LC1RF_---0LD_1RE1RD_1LA0LB_0LG1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_---0RD_1LE1LD_1RA0RB_0RG1LG_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_18 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RG1LD_1RE1LB_1RA1RC_0RA0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LG1RD_1LE1RB_1LA1LC_0LA0RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_19 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA0RG_1LA0LA_0LG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA0LG_1RA0RA_0RG---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_20 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE1LD_0LE0LC_0RA1RB_0RG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LE1RD_0RE0RC_0LA1LB_0LG1LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_21 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RA0LD_1RE1LF_1RC0LC_1LC0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LA0RD_1LE1RF_1LC0RC_1RC0RF_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_22 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LF1LD_1RA1LC_1RF0LB_0RA---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RF1RD_1LA1RC_1LF0RB_0LA---_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_23 : ~halts (TM_from_str "1RB0LE_1RC0LB_1LD0RF_0LE0LA_1RA0LA_0RD0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1RD0LF_0RE0RA_1LA0RA_0LD0LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_547_24 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD1RC_1LA0RF_1LC0LA_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD1LC_1RA0LF_1RC0RA_1LB0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
