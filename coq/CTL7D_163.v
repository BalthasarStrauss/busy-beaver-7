(* CTL7D_163.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 163) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF1RD_1RA1LD_1LG0RC_0LF1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF1LD_1LA1RD_1RG0LC_0RF1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LG0LD_0LE---_1RF0LG_0RB0RF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RG0RD_0RE---_1LF0RG_0LB0LF_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LG0LD_1LE0LA_0RB0RF_---0LB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RG0RD_1RE0RA_0LB0LF_---0RB_1LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LG0LD_1LE0LA_0RB0RF_---0LB_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RG0RD_1RE0RA_0LB0LF_---0RB_1LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LG0LD_1LE0LG_0RB0RF_---0LB_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RG0RD_1RE0RG_0LB0LF_---0RB_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LG0LD_1LE0LG_0RB0RF_---0LB_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RG0RD_1RE0RG_0LB0LF_---0RB_1LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LG0LD_1LE0LG_0RB1RF_---0LG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RG0RD_1RE0RG_0LB1LF_---0RG_1LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LB1LD_0RF0LE_1RA1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RB1RD_0LF0RE_1LA1LG_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_163_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LE1RG_1RF0LC_1RB0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0RE1LG_1LF0RC_1LB0LD_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG0LD_1LE0LA_0RB0RF_---0LB_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG0RD_1RE0RA_0LB0LF_---0RB_0LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_0LB0LD_0RF1RG_0RA---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LA0RD_0RB0RD_0LF1LG_0LA---_1RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RB1LD_1RE0LC_---1RF_1LC0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LB1RD_1LE0RC_---1LF_1RC0RG_1LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RB1LD_1RE0LC_---1RF_1LC0LG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LB1RD_1LE0RC_---1LF_1RC0RG_1LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF0LD_1LA0LA_0RB1LD_---0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LF0RD_1RA0RA_0LB1RD_---0RG_0RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_1RE0LC_---1RF_1LC0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LF1RD_1LE0RC_---1LF_1RC0RG_1LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_15 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LG1LD_1LE0LF_1LF0RA_1RC0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RG1RD_1RE0RF_1RF0LA_1LC0RE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_16 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LA1LD_0RE0LF_0RD1RB_0LG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_0RA1RD_0LE0RF_0LD1LB_0RG---_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_17 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_0LB1LF_0RA0LG_1LE---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LA0RD_0RB1RF_0LA0RG_1RE---_0LE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_18 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0LE---_1LA0LG_0RA1LA_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_0RE---_1RA0RG_0LA1RA_0RF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_19 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0LE---_1LA0LG_0RG0RD_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_0RE---_1RA0RG_0LG0LD_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_20 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_0LE---_1LA0LG_0RG1LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_0RE---_1RA0RG_0LG1RA_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_21 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LG0LD_0LE---_1LA0LG_0RA1LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RG0RD_0RE---_1RA0RG_0LA1RA_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_22 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LG0LD_0LE---_1LA0LG_0RG1LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RG0RD_0RE---_1RA0RG_0LG1RA_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_23 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LG0LD_0LE---_1LA0LG_0RG1LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RG0RD_0RE---_1RA0RG_0LG1RG_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_163_24 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RC1LD_1LE0LF_1LF0RA_1RC0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LC1RD_1RE0RF_1RF0LA_1LC0RE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
