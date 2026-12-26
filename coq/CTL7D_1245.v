(* CTL7D_1245.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1245) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1245_00 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD1RA_0LE0LG_0RC1LA_---0LD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD1LA_0RE0RG_0LC1RA_---0RD_0RC1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_01 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD1RE_0LE0RB_1LG1LA_---0LE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD1LE_0RE0LB_1RG1RA_---0RE_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_02 : ~halts (TM_from_str "1RB1LF_1RC0RF_0LD1LC_0LE1LE_1RB1LA_1RG1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_0RD1RC_0RE1RE_1LB1RA_1LG1RD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_03 : ~halts (TM_from_str "1RB1LF_1RC0RF_0RD0LG_1RE1RB_1LA1LF_0RC0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_0LD0RG_1LE1LB_1RA1RF_0LC0RE_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_04 : ~halts (TM_from_str "1RB1LF_1RC0RF_0RD1RB_1LD0LE_0RG0LF_1RE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_0LD1LB_1RD0RE_0LG0RF_1LE0RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_05 : ~halts (TM_from_str "1RB1LF_1RC0RF_0RD1RC_1LE---_1LA0LE_0RG0LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_0LD1LC_1RE---_1RA0RE_0LG0RG_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_06 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD0LB_1LF0RE_---1LC_1RG0LC_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD0RB_1RF0LE_---1RC_1LG0RC_1LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_07 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD0RA_1LB1LE_1LG0LD_0RF0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD0LA_1RB1RE_1RG0RD_0LF0RA_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_08 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD0RB_0RA0LE_0LF1LB_0LD0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD0LB_0LA0RE_0RF1RB_0RD0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_09 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD1RB_0LF0LE_1RG0LD_1LE1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD1LB_0RF0RE_1LG0RD_1RE1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_10 : ~halts (TM_from_str "1RB1LF_1RC0RF_1RD1RF_1RE---_1LA1RF_0RG0LA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1LD1LF_1LE---_1RA1LF_0LG0RA_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD---_0LE1LD_0RF0LA_1RA0LF_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD---_0RE1RD_0LF0RA_1LA0RF_1LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1245_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0LF_0RD1LE_1RA1LC_0LE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD0RF_0LD1RE_1LA1RC_0RE0RA_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1245_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0LF_0RE1LE_1RA1LC_0LE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD0RF_0LE1RE_1LA1RC_0RE0RA_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD1LC_1LE1LC_1RA0RD_---1LA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD1RC_1RE1RC_1LA0LD_---1RA_1LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_15 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD1LC_1LE1RD_1RA0LC_---1LA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD1RC_1RE1LD_1LA0RC_---1RA_1LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_16 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0RD_0LE0LA_1LA0LE_---1LD_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0LD_0RE0RA_1RA0RE_---1RD_1RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_17 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0RF_0LE0LD_1LA1LD_1RB0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0LF_0RE0RD_1RA1RD_1LB0RF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_18 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD1RC_0RE1RE_0LE1RF_1LA0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD1LC_0LE1LE_0RE1LF_1RA0RA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_19 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0LC_1RA1LE_0LG1LD_---1LG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0RC_1LA1RE_0RG1RD_---1RG_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1245_20 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0LG_---0RE_1LF1LE_0LA0LB_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0RG_---0LE_1RF1RE_0RA0RB_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_21 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RC_1RA0LE_0LC1LE_---1LA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LC_1LA0RE_0RC1RE_---1RA_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_22 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_23 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1245_24 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_0RB0LE_0LA1LF_1LA0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_0LB0RE_0RA1RF_1RA0LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
