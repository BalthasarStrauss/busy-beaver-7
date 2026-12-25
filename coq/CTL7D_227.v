(* CTL7D_227.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 227) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_00 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1LE_0RE0RC_1RA1RF_0RG0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD1RE_0LE0LC_1LA1LF_0LG0LC_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_01 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1LE_0RE0RG_1RA1RF_0RB0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD1RE_0LE0LG_1LA1LF_0LB0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_02 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1LE_0RE0RG_1RA1RF_0RB0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD1RE_0LE0LG_1LA1LF_0LB0LC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_03 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1LE_0RE1LD_1RA1RF_0RG0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD1RE_0LE1RD_1LA1LF_0LG0LC_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_04 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1LE_0RE1LE_1RA1RF_0RG0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD1RE_0LE1RE_1LA1LF_0LG0LC_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_05 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1LE_0RE1RG_1RA1RF_0RB0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD1RE_0LE1LG_1LA1LF_0LB0LC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_06 : ~halts (TM_from_str "1RB0LA_1LC---_1LD1LC_0RE0LA_1RF0LD_0RA0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1RD1RC_0LE0RA_1LF0RD_0LA0LG_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_07 : ~halts (TM_from_str "1RB0LA_1LC---_1LF1LD_1RE1LG_1RA0RF_1RE0LC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1RF1RD_1LE1RG_1LA0LF_1LE0RC_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_08 : ~halts (TM_from_str "1RB0LA_1LC0LB_1RD1LA_1RA0RE_1RF1LF_0RG---_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RB_1LD1RA_1LA0LE_1LF1RF_0LG---_1LC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_09 : ~halts (TM_from_str "1RB0LA_1LC0LB_1RD1LA_1RA0RE_1RF1RD_0RG---_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RB_1LD1RA_1LA0LE_1LF1LD_0LG---_1LC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_10 : ~halts (TM_from_str "1RB0LA_1LC0LC_1LD1LB_1RE1LF_1RG1RD_---1RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_1RD1RB_1LE1RF_1LG1LD_---1LG_1LA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_227_11 : ~halts (TM_from_str "1RB0LA_1LC0LC_1LD1LC_1RE1RA_1RA1RF_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_1RD1RC_1LE1LA_1LA1LF_---0LG_0LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_12 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LA0LC_---0LE_1RF0LD_0RG---_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RA0RC_---0RE_1LF0RD_0LG---_1LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_227_13 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LA1LC_---0RE_1RF1RG_0LG1RD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RA1RC_---0LE_1LF1LG_0RG1LD_1LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_227_14 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LA1LC_---0RE_1RF1RG_1LC1RD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RA1RC_---0LE_1LF1LG_1RC1LD_1LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_15 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1LA0LC_0RG0LF_1RE0RD_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1RA0RC_0LG0RF_1LE0LD_1LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_227_16 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LG0LD_1RE---_1RF1LA_0RF0RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RG0RD_1LE---_1LF1RA_0LF0LB_0RG1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_17 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RD0LB_1RE0RC_1RF0RG_1LA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LD0RB_1LE0LC_1LF0LG_1RA1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_18 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LD0LC_0LE1LD_1RE1RF_0RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RD0RC_0RE1RD_1LE1LF_0LA0LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_19 : ~halts (TM_from_str "1RB0LA_1LC0RA_0LD0LB_1RE0LG_0RF0LB_1RA0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LA_0RD0RB_1LE0RG_0LF0RB_1LA0LC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_227_20 : ~halts (TM_from_str "1RB0LA_1LC0RA_0LG1LD_0RE0RF_---0LF_1LC1RD_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LA_0RG1RD_0LE0LF_---0RF_1RC1LD_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_21 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RE0LD_1LB0LG_0LG0RF_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LE0RD_1RB0RG_0RG0LF_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_22 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RE0LD_1LB0LG_1RB0RF_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LE0RD_1RB0RG_1LB0LF_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_23 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RF0LD_0LE0LE_0RF1LD_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LF0RD_0RE0RE_0LF1RD_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_227_24 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RF0RD_1RG0LE_1LB1LA_0RB0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LF0LD_1LG0RE_1RB1RA_0LB0RE_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
