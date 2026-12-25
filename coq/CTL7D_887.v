(* CTL7D_887.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 887) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_00 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LG_0LE1LG_---0LF_1LG1LD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RG_0RE1RG_---0RF_1RG1RD_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_01 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LG_0LE1LG_---0LF_1RA1LD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RG_0RE1RG_---0RF_1LA1RD_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_02 : ~halts (TM_from_str "1RB1LB_0RC0LA_1RD0LA_0LE1RG_1RF1LE_---1RC_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1LD0RA_0RE1LG_1LF1RE_---1LC_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_03 : ~halts (TM_from_str "1RB1LB_0RC0LA_1RD0LA_0LE1RG_1RF1LE_---1RC_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1LD0RA_0RE1LG_1LF1RE_---1LC_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_04 : ~halts (TM_from_str "1RB1LB_0RC0LA_1RD0LF_1LE1LG_0LF0LE_1RA0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1LD0RF_1RE1RG_0RF0RE_1LA0RD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_887_05 : ~halts (TM_from_str "1RB1LB_0RC0LA_1RD1RA_1RE0RD_1LF0LE_---1LG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1LD1LA_1LE0LD_1RF0RE_---1RG_1LC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_887_06 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD0RA_0LE---_0LG1LF_0RG0LG_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RB_1RD0LA_0RE---_0RG1RF_0LG0RG_1LG1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_07 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD0RD_0LE1RG_0RF1LA_1LG---_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RB_1RD0LD_0RE1LG_0LF1RA_1RG---_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_08 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD0RD_0LE1RG_1RF0LC_1LA---_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RB_1RD0LD_0RE1LG_1LF0RC_1RA---_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_09 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD0RD_0LE1RG_1RF1LA_1LA---_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RB_1RD0LD_0RE1LG_1LF1RA_1RA---_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_10 : ~halts (TM_from_str "1RB1LB_0RC0LC_0LD0RF_1LE---_1LG0LA_0LB0RA_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RC_0RD0LF_1RE---_1RG0RA_0RB0LA_1LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_11 : ~halts (TM_from_str "1RB1LB_0RC0LC_1RD0LC_1RE---_1RF0RB_0LG0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RC_1LD0RC_1LE---_1LF0LB_0RG0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_12 : ~halts (TM_from_str "1RB1LB_0RC0LD_0RD0LA_1LE0LF_1LA1LG_1RC1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_0LD0RA_1RE0RF_1RA1RG_1LC1LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_13 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_0LG1LE_0LF1LA_1RB0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RA1LC_0RG1RE_0RF1RA_1LB0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_14 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_0LG1LE_0LF1LA_1RB0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RA1LC_0RG1RE_0RF1RA_1LB0LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_15 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RE_1LB0LA_1RF0RD_1LA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LE_1RB0RA_1LF0LD_1RA1LG_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_16 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0LA_1LE0RB_1LF1LD_0LA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD0RA_1RE0LB_1RF1RD_0RA1RG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_17 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0LA_1LE1RF_1LB1LE_1RG1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD0RA_1RE1LF_1RB1RE_1LG1LC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_18 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0LA_1LE1RG_1RF1LE_---1LA_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD0RA_1RE1LG_1LF1RE_---1RA_1LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_887_19 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0LE_1LA1RF_1LC0LE_1RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD0RE_1RA1LF_1RC0RE_1LG---_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_20 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RF_0LE0LA_---1LA_1RG1RF_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1LF_0RE0RA_---1RA_1LG1LF_1LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_21 : ~halts (TM_from_str "1RB1LB_0RC0LE_0LD1LG_1LE0RB_0RF1LC_0RA1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_0RD1RG_1RE0LB_0LF1RC_0LA1LF_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_22 : ~halts (TM_from_str "1RB1LB_0RC0LE_0RD0LA_1LE0LA_1LF1LG_1LB1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_0LD0RA_1RE0RA_1RF1RG_1RB1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_23 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LB1RD_1RE1RG_0LF1LC_0RB1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1RB1LD_1LE1LG_0RF1RC_0LB1RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_887_24 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD1RC_1RA0RF_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD1LC_1LA0LF_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
