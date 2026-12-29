(* CTL7D_6187.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6187) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_00 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RA_1LE1RC_0RF0LA_---0RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LA_1RE1LC_0LF0RA_---0LG_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6187_01 : ~halts (TM_from_str "1RB0LE_0LB0LC_0RD0LG_1LE1LC_0RF0LA_1RD1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB0RC_0LD0RG_1RE1RC_0LF0RA_1LD1LF_---0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_02 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0RA_1RE0RB_1LE1LF_---0LG_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0LA_1LE0LB_1RE1RF_---0RG_0RG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RG_1LA1RF_0LD0RA_0LA1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LG_1RA1LF_0RD0LA_0RA1LE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1LC_1LF1LE_---0RC_0RG1LF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1RC_1RF1RE_---0LC_0LG1RF_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_05 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA0LG_0LD0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA0RG_0RD0LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_06 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LD1RC_1RE1LB_1LA1RD_---1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_1RD1LC_1LE1RB_1RA1LD_---1RG_0RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6187_07 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1LG_0RE0LE_1LF0RA_1LD0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1RG_0LE0RE_1RF0LA_1RD0RC_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_08 : ~halts (TM_from_str "1RB0LF_1LC0LD_---1LD_1RE1LE_0RA0LB_0RG1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_---1RD_1LE1RE_0LA0RB_0LG1LG_1RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_---0LD_1RE0LC_1LF1RB_1RD1LG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---0RD_1LE0RC_1RF1LB_1LD1RG_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RB_0RB0LE_1LA1LA_0LD1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LB_0LB0RE_1RA1RA_0RD1RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RE_0LE---_1LA0RB_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0LE_0RE---_1RA0LB_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_12 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RF_0RD1RE_1LA0RC_1LB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LF_0LD1LE_1RA0LC_1RB1RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6187_13 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD1LA_0RE0LF_1RC1RE_0LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD1RA_0LE0RF_1LC1LE_0RA0RD_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6187_14 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD1LB_0RE0LF_1RC1RE_0LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD1RB_0LE0RF_1LC1LE_0RA0RD_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_15 : ~halts (TM_from_str "1RB0LG_1LC---_0RF1LD_1LE1RF_1RC0LG_1LB1RA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_0LF1RD_1RE1LF_1LC0RG_1RB1LA_0RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_16 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LF0LD_1RE0RD_0RE1LA_0LC1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RF0RD_1LE0LD_0LE1RA_0RC1RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD1LF_0RD1RE_1LC1RF_1LA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0RD1RF_0LD1LE_1RC1LF_1RA0LE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_18 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1RG_1LF---_0LC0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1LG_1RF---_0RC0RE_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_19 : ~halts (TM_from_str "1RB0RA_1RC1LA_1LD1RA_1LF0LE_1RF0LD_1LG---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RA_1RD1LA_1RF0RE_1LF0RD_1RG---_0RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_20 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LG0RD_1LA1LE_0RF0LF_---1LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RG0LD_1RA1RE_0LF0RF_---1RG_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_21 : ~halts (TM_from_str "1RB0RC_1RC0RC_1LD1RA_1LG0LE_1LG0RF_0RB---_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LC_1RD1LA_1RG0RE_1RG0LF_0LB---_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_22 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE1LF_0RF1LB_0LB1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE1RF_0LF1RB_0RB1RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_23 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG1LD_0LE0LD_0RA1LB_0RD1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RG1RD_0RE0RD_0LA1RB_0LD1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6187_24 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG1LD_0LE0LD_0RA1LB_0RD1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RG1RD_0RE0RD_0LA1RB_0LD1LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
