(* CTL7D_2547.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2547) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_00 : ~halts (TM_from_str "1RB1RC_1LC1RF_---1LD_0RE0LG_1LA1LE_0RA1RB_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_---1RD_0LE0RG_1RA1RE_0LA1LB_0RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_01 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0LA_1LD0LE_1RG0LF_1LE0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0LD0RA_1RD0RE_1LG0RF_1RE0RE_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_02 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1LE_0RB1LA_0LD0LC_0RG1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1RE_0LB1RA_0RD0RC_0LG1LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_03 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD1RB_---1LE_0LG1LB_0RA0LD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD1LB_---1RE_0RG1RB_0LA0RD_0LB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_04 : ~halts (TM_from_str "1RB1RD_0LC---_0RA0RD_1RE1RB_0LF0RF_1RC0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0LA0LD_1LE1LB_0RF0LF_1LC0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_05 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RD1LC_---1RE_1RA0LF_1LA1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LG_1LD1RC_---1LE_1LA0RF_1RA1RF_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_06 : ~halts (TM_from_str "1RB1RD_0LC1LB_1LD0LB_0RE1RF_1RG1LF_0RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RB_1RD0RB_0LE1LF_1LG1RF_0LA0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2547_07 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RA_0LE1RF_1LC1LE_1RC0RG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0LD1LA_0RE1LF_1RC1RE_1LC0LG_0LF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_08 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LC1LD_0RE1LG_1RF0LE_0RA---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1RC1RD_0LE1RG_1LF0RE_0LA---_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_09 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LD1RF_0LE0LF_1LA0RC_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RB_1RD1LF_0RE0RF_1RA0LC_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_10 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE0LC_1LF1LD_0LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD0LA_0RE0RC_1RF1RD_0RG0RD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2547_11 : ~halts (TM_from_str "1RB1RD_0RC1RE_0LD0RA_0RE---_1LF1RB_0LG0LF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LE_0RD0LA_0LE---_1RF1LB_0RG0RF_1LB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_12 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA1LC_0RG0LE_1LB1LF_0LB---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA1RC_0LG0RE_1RB1RF_0RB---_1LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_13 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA1LB_0RF0RE_1RG1LC_1LB0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA1RB_0LF0LE_1LG1RC_1RB0LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_14 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_1LE1RF_1LC1LD_0RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_1RE1LF_1RC1RD_0LA1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_15 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LF1LD_0RE0LE_0RG0LB_1RB1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RF1RD_0LE0RE_0LG0RB_1LB1LA_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_16 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA1RA_1LE0RC_1RA0LF_1RB0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LA1LA_1RE0LC_1LA0RF_1LB0RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_17 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0LD1RE_0RA1RF_0RG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0RD1LE_0LA1LF_0LG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_18 : ~halts (TM_from_str "1RB1RD_1RC1RA_1RD0RB_1LE1RE_1RF0LA_1LG---_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1LD0LB_1RE1LE_1LF0RA_1RG---_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_19 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD---_1LE1RA_1RG0LF_1RE0LE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD---_1RE1LA_1LG0RF_1LE0RE_0RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_20 : ~halts (TM_from_str "1RB1RE_0LC0RG_---1LD_1RA1LF_1LC0RA_1LD0LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_---1RD_1LA1RF_1RC0LA_1RD0RG_0RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_21 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RA0LB_1RA1LB_1RF0RG_1RA---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_1LA0RB_1LA1RB_1LF0LG_1LA---_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_22 : ~halts (TM_from_str "1RB1RE_0RC0LC_1RD0LC_1RE---_1RF0RB_1LG0RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RC_1LD0RC_1LE---_1LF0LB_1RG0LA_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2547_23 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD0RF_1LE0RE_1RF1LE_1RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD0LF_1RE0LE_1LF1RE_1LA0RG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2547_24 : ~halts (TM_from_str "1RB1RE_0RC0RD_0RD1LE_1LE0RA_0LF---_1LG0LE_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_0LD1RE_1RE0LA_0RF---_1RG0RE_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
