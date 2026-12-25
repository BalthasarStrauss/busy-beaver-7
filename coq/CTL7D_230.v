(* CTL7D_230.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 230) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_00 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LD1LD_0RD0LE_1LA---_1RG1LA_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RD1RD_0LD0RE_1RA---_1LG1RA_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_01 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LG0LD_0RE0LD_1LA0LG_1RF1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RG0RD_0LE0RD_1RA0RG_1LF1LC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_02 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LG1LD_0LE1LA_1RA0LC_0RD0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RG1RD_0RE1RA_1LA0RC_0LD0LE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_03 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RA1LD_0LE0LA_1LF1LB_1RG0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1LA1RD_0RE0RA_1RF1RB_1LG0LC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_230_04 : ~halts (TM_from_str "1RB0LA_1LC0RG_---0LD_1LE1LD_0RF1RA_1LE1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_---0RD_1RE1RD_0LF1LA_1RE1LA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_230_05 : ~halts (TM_from_str "1RB0LA_1LC0RG_---0LD_1LE1LD_0RF1RA_1LG1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_---0RD_1RE1RD_0LF1LA_1RG1LA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_230_06 : ~halts (TM_from_str "1RB0LA_1LC0RG_---0LD_1LE1LD_0RF1RA_1RA1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_---0RD_1RE1RD_0LF1LA_1LA1LA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_07 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LA1LD_0LE0LE_1LF0LG_0RB---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0RA1RD_0RE0RE_1RF0RG_0LB---_0LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_08 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LA1LD_0LE0RC_1LF0LG_0RB---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0RA1RD_0RE0LC_1RF0RG_0LB---_0LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_09 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LD1LC_0LE0LB_1RF1RB_1RA---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0RD1RC_0RE0RB_1LF1LB_1LA---_0RD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_230_10 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LG0LD_1LE1LD_0RF1RA_1LC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0RG0RD_1RE1RD_0LF1LA_1RC1LA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_230_11 : ~halts (TM_from_str "1RB0LA_1LC0RG_0RE0LD_1LE1LD_0RF1RA_1LC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0LE0RD_1RE1RD_0LF1LA_1RC1LA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_12 : ~halts (TM_from_str "1RB0LA_1LC0RG_0RE1LD_0LB1LA_---1RF_0RE1RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0LE1RD_0RB1RA_---1LF_0LE1LG_1RD0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_230_13 : ~halts (TM_from_str "1RB0LA_1LC0RG_0RF0LD_1LE1LD_0RF1RA_1LC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0LF0RD_1RE1RD_0LF1LA_1RC1LA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_14 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RD0LB_0RE0RC_0RF---_1LA1RF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1LD0RB_0LE0LC_0LF---_1RA1LF_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_15 : ~halts (TM_from_str "1RB0LA_1LC1LA_---1LD_0LE0LB_0RF0LF_0RG1RF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RA_---1RD_0RE0RB_0LF0RF_0LG1LF_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_16 : ~halts (TM_from_str "1RB0LA_1LC1LA_---1LD_0LE0LB_1LF0LF_0RG1RF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RA_---1RD_0RE0RB_1RF0RF_0LG1LF_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_17 : ~halts (TM_from_str "1RB0LA_1LC1LB_0RD1LA_0LG1RE_---1RF_0RD1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_0LD1RA_0RG1LE_---1LF_0LD1LG_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_18 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RD1LA_1RF1RE_1RE0RD_1RG0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_1LD1RA_1LF1LE_1LE0LD_1LG0RC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_19 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RE1LD_0LB0LA_0RG0RF_0RF0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_1LE1RD_0RB0RA_0LG0LF_0LF0LC_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_20 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RE1LD_0LB0LA_1RG0RF_0RF0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_1LE1RD_0RB0RA_1LG0LF_0LF0LC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_230_21 : ~halts (TM_from_str "1RB0LA_1LC1LC_0RD0LC_1RE---_1RG0RF_1RA1LE_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RC_0LD0RC_1LE---_1LG0LF_1LA1RE_1RA1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_22 : ~halts (TM_from_str "1RB0LA_1LC1LE_---0LD_1LA0LC_1RE0RF_1RF0LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RE_---0RD_1RA0RC_1LE0LF_1LF0RG_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_23 : ~halts (TM_from_str "1RB0LA_1LC1LE_0RE1LD_0LC1RA_1RF0RG_1LB0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RE_0LE1RD_0RC1LA_1LF0LG_1RB0LD_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_230_24 : ~halts (TM_from_str "1RB0LA_1LC1LF_0RG1LD_1RE1RA_1RG0LF_1RC0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RF_0LG1RD_1LE1LA_1LG0RF_1LC0RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
