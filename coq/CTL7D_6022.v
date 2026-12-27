(* CTL7D_6022.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6022) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6022_00 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LE0LD_0RB0LC_1RF0RB_---0LG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RE0RD_0LB0RC_1LF0LB_---0RG_0RE0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_01 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LG0LD_1LE0RF_1RA0RC_1LB1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RG0RD_1RE0LF_1LA0LC_1RB1LD_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_02 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD0RC_1LC1LE_---1LF_1RG1LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1RD0LC_1RC1RE_---1RF_1LG1RG_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_03 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD1LC_0RE0RA_0LF---_1LF1LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD1RC_0LE0LA_0RF---_1RF1RG_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_04 : ~halts (TM_from_str "1RB1RB_0RC1LC_1LD1RC_1LE1LF_---0RA_1RE1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RC_1RD1LC_1RE1RF_---0LA_1LE1RG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_05 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_1LA---_1LF0RA_0LC1LG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE1RD_1RA---_1RF0LA_0RC1RG_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_06 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LF0RD_1RA1LE_0LD---_1LG0LA_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RF0LD_1LA1RE_0RD---_1RG0RA_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_07 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RA1RD_1RE---_1LB1RC_1RG1LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RF_1LA1LD_1LE---_1RB1LC_1LG1RG_0LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_08 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RE_0RE1RA_1RF0RA_1LG0LF_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD1LE_0LE1LA_1LF0LA_1RG0RF_1RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_09 : ~halts (TM_from_str "1RB1RC_0RC0RF_0LD1RA_1LE0RG_1LB0LE_0RG1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_0RD1LA_1RE0LG_1RB0RE_0LG1LC_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_10 : ~halts (TM_from_str "1RB1RC_0RC1LE_0LD0RA_1LB1RG_1LF1LG_1RC0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_0RD0LA_1RB1LG_1RF1RG_1LC0RC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_11 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1LB_0LE1LD_0RF1RC_0RG1RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA1RB_0RE1RD_0LF1LC_0LG1LC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_12 : ~halts (TM_from_str "1RB1RC_1LC1LB_1LD1RA_1RE0LD_1LF1RG_---0RC_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1RD1LA_1LE0RD_1RF1LG_---0LC_0LB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_13 : ~halts (TM_from_str "1RB1RC_1LC1RC_1RG0LD_1LE1LF_0RF1LC_---0RC_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1LG0RD_1RE1RF_0LF1RC_---0LC_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_14 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RG_0RF0LE_0LD0LC_0LA0RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LG_0LF0RE_0RD0RC_0RA0LG_0LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_15 : ~halts (TM_from_str "1RB1RC_1RC0RD_1RD1LF_1LE1RA_0RC0LE_0RG0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1LD1RF_1RE1LA_0LC0RE_0LG0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_16 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD1LC_1RA0LE_0RA1LE_0LG1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_1RD1RC_1LA0RE_0LA1RE_0RG1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_17 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD1RG_0LE0LB_0RF1LE_0RG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_0RD1LG_0RE0RB_0LF1RE_0LG1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_18 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1LG_1LE1RA_0RA0LC_1LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_1RD1RG_1RE1LA_0LA0RC_1RA0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_19 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1LG_1LE1RA_1RB0LC_1LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_1RD1RG_1RE1LA_1LB0RC_1RA0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_20 : ~halts (TM_from_str "1RB1RD_1LC---_0LE1RA_0RB0RG_0LC0RF_0RF0RD_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RE1LA_0LB0LG_0RC0LF_0LF0LD_0RB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_21 : ~halts (TM_from_str "1RB1RD_1LC0LE_0LC1RA_0RB0RD_0RF1LD_1LG1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0RC1LA_0LB0LD_0LF1RD_1RG1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_22 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RD0LC_1RA0RA_0LA1LF_0LG1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LD0RC_1LA0LA_0RA1RF_0RG1RB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6022_23 : ~halts (TM_from_str "1RB1RD_1LC0RB_0RF1RA_1LE---_0LG1RB_0LD0RC_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_0LF1LA_1RE---_0RG1LB_0RD0LC_0RE1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6022_24 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LC1RA_0RE0RB_0RF---_1LG0RD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RC1LA_0LE0LB_0LF---_1RG0LD_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
