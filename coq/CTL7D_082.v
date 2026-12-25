(* CTL7D_082.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 82) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_00 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RE_0LA1LD_0RF0LA_0LA1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD0LE_0RA1RD_0LF0RA_0RA1RB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_01 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RF_1RE1LD_0LA1LB_0RE0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD0LF_1LE1RD_0RA1RB_0LE0RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_02 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD---_1RE0RF_1LF0LA_0RB0LB_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD---_1LE0LF_1RF0RA_0LB0RB_1LD1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_03 : ~halts (TM_from_str "1RB0LG_1RC0LB_0RD1LD_0RE1RG_1RF0LF_1RG---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_0LD1RD_0LE1LG_1LF0RF_1LG---_1RA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_04 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD1RE_1RF0LC_0RF---_1RA0LG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1RD1LE_1LF0RC_0LF---_1LA0RG_1RB0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_05 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD0RF_0LE1LD_1LA0LC_0RB1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD0LF_0RE1RD_1RA0RC_0LB1LF_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_06 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RB_0RE1LE_0RF1LA_1LB1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD0LB_0LE1RE_0LF1RA_1RB1LE_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_07 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RF_0LA0LE_0RB0LB_1RA---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD0LF_0RA0RE_0LB0RB_1LA---_0LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_08 : ~halts (TM_from_str "1RB0LG_1RC0LE_0RD0RB_1LA1LD_0RA1LF_1LB0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_0LD0LB_1RA1RD_0LA1RF_1RB0RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_09 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RE_0LA1LC_0RB1RF_0RG---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0LE_0RA1RC_0LB1LF_0LG---_1RD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0LG_1RE0LF_0RF---_0LG1RA_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0RG_1LE0RF_0LF---_0RG1LA_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_11 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1LB_1RE0LF_0RF---_0LG1RA_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1RB_1LE0RF_0LF---_0RG1LA_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_12 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_0RA1LE_0LD0LF_1LA---_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LB_0LA1RE_0RD0RF_1RA---_0RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_13 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RE_1LB0LD_1LF0RF_---1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LE_1RB0RD_1RF0LF_---1LG_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_14 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RG_0RA0LE_1LB1LF_1RF0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LG_0LA0RE_1RB1RF_1LF0RD_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_15 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RG_0RG0LE_1LB1LF_1RF0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LG_0LG0RE_1RB1RF_1LF0RD_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_16 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RD_1LE1RB_1LB0LF_0RD1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LD_1RE1LB_1RB0RF_0LD1RA_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_17 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RG_1LE---_1LB0LF_0RG1LA_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LG_1RE---_1RB0RF_0LG1RA_1RE1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_18 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD1RA_1LE0RE_0LF---_1RB0LA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_0LD1LA_1RE0LE_0RF---_1LB0RA_1RF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_19 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LB0RD_1LE1RB_1LF0LF_0LA0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RB0LD_1RE1LB_1RF0RF_0RA0RB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_20 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB1LF_1LE1RD_1RE0LF_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB1RF_1RE1LD_1LE0RF_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_21 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD0RF_0LE0LC_0RA0LF_1LA1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1LD0LF_0RE0RC_0LA0RF_1RA1RD_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_22 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG0RG_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_23 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1RG_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_082_24 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LC_1LA1LC_---0RF_0RA1RF_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0RC_1RA1RC_---0LF_0LA1LF_0LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
