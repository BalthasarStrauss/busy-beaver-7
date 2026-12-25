(* CTL7D_840.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 840) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_00 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_1LE1LE_1RG1RF_---0RC_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_1RE1RE_1LG1LF_---0LC_1LA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_01 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LD0LC_0LE0LD_1RE0RF_1RA---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1RD0RC_0RE0RD_1LE0LF_1LA---_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_02 : ~halts (TM_from_str "1RB0LA_1RC0LG_0RD---_0RE0LG_1RF0RA_1LD0RG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_0LD---_0LE0RG_1LF0LA_1RD0LG_1RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_03 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RE_1RE1LA_0RF1RA_1RB0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LE_1LE1RA_0LF1LA_1LB0LG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_04 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD0LA_1LE0RE_1RB0LG_1LF1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD0RA_1RE0LE_1LB0RG_1RF1LE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_05 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RD_0RA0LE_0LD0LF_0LG---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LD_0LA0RE_0RD0RF_0RG---_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_06 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD1RF_1LE1LD_0LF0LE_1RG0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD1LF_1RE1RD_0RF0RE_1LG0LA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_840_07 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD0LD_1LE0LF_1LC0LE_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD0RD_1RE0RF_1RC0RE_1LA1LG_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_840_08 : ~halts (TM_from_str "1RB0LB_0LC0RD_0RF1LD_0LE0LG_1RC1LG_---1RA_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_0LF1RD_0RE0RG_1LC1RG_---1LA_1RD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_09 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LE1RD_1RC0RC_1LA0LE_1RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RE1LD_1LC0LC_1RA0RE_1LA0LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_10 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LD1LB_1RE---_1RB1LF_0RA1LE_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RD1RB_1LE---_1LB1RF_0LA1RE_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_11 : ~halts (TM_from_str "1RB0LB_0RC0LD_1RD1LC_1LE0RG_---0LF_1LG0LB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RD_1LD1RC_1RE0LG_---0RF_1RG0RB_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_12 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD0LE_0LA0LC_1RE0RF_0RD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD0RE_0RA0RC_1LE0LF_0LD0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_13 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD0LD_1RE1LG_1LF0LA_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD0RD_1LE1RG_1RF0RA_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_14 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RD0LB_0RA0RE_0LE0RF_1RC---_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1LD0RB_0LA0LE_0RE0LF_1LC---_1RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_15 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RD1LD_1RE0LC_0RA1RF_0RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1LD1RD_1LE0RC_0LA1LF_0LD1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_16 : ~halts (TM_from_str "1RB0LB_1RC---_0RD1LD_1LE1RD_1LF0RG_0LA0LE_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_0LD1RD_1RE1LD_1RF0LG_0RA0RE_0LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_17 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0LA_1RE---_0RF0RD_1LG1RB_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0RA_1LE---_0LF0LD_1RG1LB_0RG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_18 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1LD_0LE1RG_1RF1LE_1LD1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1RD_0RE1LG_1LF1RE_1RD1LB_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_19 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD---_1LE0LB_1LF1LG_1RA0LD_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0LD---_1RE0RB_1RF1RG_1LA0RD_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_20 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0LC_1LE1RD_1LG0LF_---0RD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0RC_1RE1LD_1RG0RF_---0LD_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_21 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RF_1LB1RG_1LB0LB_---1RC_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0LF_1RB1LG_1RB0RB_---1LC_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_22 : ~halts (TM_from_str "1RB0LB_1RC1LG_1LD0LF_0LA0LE_1LC0RE_---0RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1RD0RF_0RA0RE_1RC0LE_---0LA_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_23 : ~halts (TM_from_str "1RB0LC_0LA0LF_1RD0LF_0RE0RG_1LF---_1LC1RB_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RF_1LD0RF_0LE0LG_1RF---_1RC1LB_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_840_24 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LD_1LE0RF_0RF0LG_1LA1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA0RD_1RE0LF_0LF0RG_1RA1LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
