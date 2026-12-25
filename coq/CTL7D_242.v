(* CTL7D_242.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 242) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_00 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RF1LA_---0LE_1LC1LE_0RG1RF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_0LF1RA_---0RE_1RC1RE_0LG1LF_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_01 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LA0LD_1RE0RG_0LF1RD_---1LC_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_1RA0RD_1LE0LG_0RF1LD_---1RC_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_02 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LA0RD_---1RC_1RC1RF_0RE0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_1RA0LD_---1LC_1LC1LF_0LE0LG_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_03 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RG1LD_1LA0LA_---1LF_1RG0RC_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_1LG1RD_1RA0RA_---1RF_1LG0LC_0RD0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_04 : ~halts (TM_from_str "1RB0LB_1LC0LF_0LD1LB_1RE1RF_0RF0RG_0LA0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_0RD1RB_1LE1LF_0LF0LG_0RA0LD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_05 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LA0RD_---0LE_0RF1RG_1RC1RG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1RA0LD_---0RE_0LF1LG_1LC1LG_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_242_06 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LD0LC_0RE1RA_1RF1RD_1RB1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1RD0RC_0LE1LA_1LF1LD_1LB1LG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_242_07 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LD0LC_0RE1RA_1RF1RD_1RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1RD0RC_0LE1LA_1LF1LD_1LB1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_08 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LD0RA_0RE0LA_1RC1RF_0LC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1RD0LA_0LE0RA_1LC1LF_0RC1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_09 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RD0LD_1RE0LC_1RF0LE_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1LD0RD_1LE0RC_1LF0RE_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_10 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RE0LD_0LC1RG_0RF1RF_1LA1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1LE0RD_0RC1LG_0LF1LF_1RA1LD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_11 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RG0LD_0RE0LA_0RB0RG_1LD---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1LG0RD_0LE0RA_0LB0LG_1RD---_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_---1RD_1RG0LE_1LF1LE_1RA1LB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_---1LD_1LG0RE_1RF1RE_1LA1RB_0LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LE1RB_1LC1RD_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_0RE1LB_1RC1LD_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_0RF1LD_0LE0LC_1RA1LG_1RE1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_0LF1RD_0RE0RC_1LA1RG_1LE1RE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_15 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD0RA_1LE0LA_1RF0LG_0RA1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RD0LA_1RE0RA_1LF0RG_0LA1LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_16 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD1LB_1LE1LC_1RF0RG_0LA1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RD1RB_1RE1RC_1LF0LG_0RA1LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_17 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LD_1LE1RG_1RF0RD_1LC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RD_1RE1LG_1LF0LD_1RC1LA_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_18 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE0LD_0LB1LA_1RB0LF_1RG---_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE0RD_0RB1RA_1LB0RF_1LG---_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_19 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF1LD_1LA0LA_1RF0RC_1RG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF1RD_1RA0RA_1LF0LC_1LG1RC_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_242_20 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RG0LD_1LE0LA_1RB1RG_0RE---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LG0RD_1RE0RA_1LB1LG_0LE---_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_242_21 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0RC_0LC---_1LC0RG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0LC_0RC---_1RC0LG_1LB1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_22 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_1LE0LE_0LB0RG_1LD0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_1RE0RE_0RB0LG_1RD0LA_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_23 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_0LE0LA_1LA1RG_0RA1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE1RD_0RE0RA_1RA1LG_0LA1LA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_242_24 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LG1LD_0LE0LA_1LA---_0RA1RA_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RG1RD_0RE0RA_1RA---_0LA1LA_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
