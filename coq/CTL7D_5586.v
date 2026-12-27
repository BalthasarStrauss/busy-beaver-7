(* CTL7D_5586.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5586) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LD0LC_1LA0RB_---0RF_1LG1RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0RD0RC_1RA0LB_---0LF_1RG1LG_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_01 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RE0LD_1LB---_1LA0RF_1RG1RE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0LE0RD_1RB---_1RA0LF_1LG1LE_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_02 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LF1LD_0RB0LA_0LG1LC_0RA---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0RF1RD_0LB0RA_0RG1RC_0LA---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5586_03 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_0RE1LA_1RF0LC_---1RG_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_0LE1RA_1LF0RC_---1LG_0LF0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_04 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_1LF0LE_0RF0LD_1RC0RA_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LG_1RF0RE_0LF0RD_1LC0LA_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RA_1LF1LC_1LG1LA_0LF0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LA_1RF1RC_1RG1RA_0RF0LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD---_0LD1RA_0RB0RB_0RC0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD---_0RD1LA_0LB0LB_0LC0LG_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5586_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_0LG0LA_1LF0LD_1LB0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LB_0RG0RA_1RF0RD_1RB0LB_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_1LG0LA_1LF0LD_1LB0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LB_1RG0RA_1RF0RD_1RB0LB_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_09 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RC_1LE1RC_1LG0LA_1RG0LE_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LC_1RE1LC_1RG0RA_1LG0RE_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_10 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RE_1LE1RE_0LG1RA_0LG0LF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LE_1RE1LE_0RG1LA_0RG0RF_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_11 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RE_1LB1RC_1RC1LG_0LE0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD1LE_1RB1LC_1LC1RG_0RE0RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_12 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RG_1LB1RB_0LA0LE_0LB0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LG_1RB1LB_0RA0RE_0RB0RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_13 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1LE_1LE1RF_0LA1RE_0RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD1RE_1RE1LF_0RA1LE_0LB0RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_14 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA---_1LE1RE_0LB1RA_0RG0LF_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA---_1RE1LE_0RB1LA_0LG0RF_1RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_15 : ~halts (TM_from_str "1RB1LF_0RC1RF_1LD0LG_1LE---_0RB1RA_0LE1LC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_1RD0RG_1RE---_0LB1LA_0RE1RC_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_16 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RD1RC_0RE1RA_1LF0RD_0LA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1LD1LC_0LE1LA_1RF0LD_0RA0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_17 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LD1LA_1LE0RB_1LG1RA_---0LA_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RD1RA_1RE0LB_1RG1LA_---0RA_0RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_18 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD0RC_1RE0LA_1LB1RC_0LD0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1RD0LC_1LE0RA_1RB1LC_0RD0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_19 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LG1LD_0RE0LA_1RF0RF_0RB1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1RG1RD_0LE0RA_1LF0LF_0LB1RC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_20 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RB---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1LF1RD_1RA1RE_0RG0RC_0LB---_0LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_21 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RB_1LE1RA_0LA0RB_---1LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD1LB_1RE1LA_0RA0LB_---1RD_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_22 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LC0LD_1LA0RE_0RC---_0LG0RB_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RC0RD_1RA0LE_0LC---_0RG0LB_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_23 : ~halts (TM_from_str "1RB1LF_1RC1LD_0LB0RB_1LE0LA_---0RA_0RG1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_0RB0LB_1RE0RA_---0LA_0LG1RB_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5586_24 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD1LC_0LE0RB_1LA0LC_1LG0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD1RC_0RE0LB_1RA0RC_1RG0RF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
