(* CTL7D_1799.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1799) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_00 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1LB_0RE1LE_1LF---_1LG0RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD1RB_0LE1RE_1RF---_1RG0LA_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_01 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1LB_1RE1LG_0RA1RE_1LE0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD1RB_1LE1RG_0LA1LE_1RE0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_02 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1LB_1RE1LG_1RA0RA_0RC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD1RB_1LE1RG_1LA0LA_0LC0LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_03 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RD1LB_1LF0RE_1RA1RC_1RG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LD1RB_1RF0LE_1LA1LC_1LG0RB_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_04 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1LB_1RE0RA_---1RD_0RF1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1RB_1LE0LA_---1LD_0LF1LG_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_05 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1LB_1RE1RC_0RA1RE_1RG0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1RB_1LE1LC_0LA1LE_1LG0LE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_06 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1RC_1RE0LB_0RE0RA_1RG0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1LC_1LE0RB_0LE0LA_1LG0RE_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1799_07 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1RC_1RE0LB_0RE0RA_1RG1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1LC_1LE0RB_0LE0LA_1LG1LE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1799_08 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LG0RD_1RE1LE_1LF---_1RG0RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RG0LD_1LE1RE_1RF---_1LG0LG_0LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_09 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LG1LD_1LE---_1RA1LB_0RB0RA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RG1RD_1RE---_1LA1RB_0LB0LA_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_10 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD0LB_0RA0LE_1LC0RF_1RG---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD0RB_0LA0RE_1RC0LF_1LG---_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_11 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD0LB_0RA0LE_1RC0RF_1RE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD0RB_0LA0RE_1LC0LF_1LE0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_12 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD0LB_0RA0LE_1RC0RF_1RE1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD0RB_0LA0RE_1LC0LF_1LE1RG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_13 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD0LB_0RA0LE_1RG0RF_1RG---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD0RB_0LA0RE_1LG0LF_1LG---_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_14 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD1LB_0LC1LE_0RA1RE_0RG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD1RB_0RC1RE_0LA1LE_0LG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_15 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD1LB_0LC1LE_0RA1RE_0RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD1RB_0RC1RE_0LA1LE_0LG1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_16 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD1LB_0LC1RE_0RA1RE_0RG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD1RB_0RC1LE_0LA1LE_0LG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_17 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE0LD_0RE1LB_1RA1RG_1RG---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE0RD_0LE1RB_1LA1LG_1LG---_1LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1799_18 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RG0LD_1RE0LB_1RA---_1RD0RC_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LG0RD_1LE0RB_1LA---_1LD0LC_0LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_19 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RG1LD_1RE1LF_---0RD_1RA1LB_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LG1RD_1LE1RF_---0LD_1LA1RB_1RF0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_20 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RG1LD_1RE1LF_---0RD_1RA1LB_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LG1RD_1LE1RF_---0LD_1LA1RB_1RF1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_21 : ~halts (TM_from_str "1RB1RF_1LC0LD_---0LD_1RE0LE_0RF1LB_1LG1RE_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_---0RD_1LE0RE_0LF1RB_1RG1LE_0RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_22 : ~halts (TM_from_str "1RB1RF_1LC0LD_---1LD_1LE1LB_1RA1LE_0RE1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_---1RD_1RE1RB_1LA1RE_0LE1LG_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1799_23 : ~halts (TM_from_str "1RB1RF_1LC0LD_0LD0LB_1RE1LG_0RA0RB_1RE---_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_0RD0RB_1LE1RG_0LA0LB_1LE---_1LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1799_24 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RA0LD_1RE1LB_1LA---_1RG0RA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_0LA0RD_1LE1RB_1RA---_1LG0LA_0LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
