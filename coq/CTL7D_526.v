(* CTL7D_526.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 526) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_526_00 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RE0LD_1LC0LB_0RF0RC_1RA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1LE0RD_1RC0RB_0LF0LC_1LA0LA_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_526_01 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LF0LD_1LE1RF_1RC0LG_1RG---_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0RF0RD_1RE1LF_1LC0RG_1LG---_0RD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_526_02 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LF0LD_1LE1RF_1RD0LG_1RG---_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0RF0RD_1RE1LF_1LD0RG_1LG---_0RD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_03 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RB0LD_1LE0LG_1LF0LE_1LC0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LB0RD_1RE0RG_1RF0RE_1RC0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_04 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LF1LD_1LE0RD_1LA---_0LC1RG_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_0RF1RD_1RE0LD_1RA---_0RC1LG_1RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_05 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LF1LD_1LE0RD_1LA---_0LC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_0RF1RD_1RE0LD_1RA---_0RC1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_06 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LF1LD_1LE0RG_1LA---_0LC1RG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_0RF1RD_1RE0LG_1RA---_0RC1LG_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_07 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LG1RD_1RE1LD_1LG0RF_---0LC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RG1LD_1LE1RD_1RG0LF_---0RC_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_08 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LG1RD_1RE1LD_1LG0RF_---0LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RG1LD_1LE1RD_1RG0LF_---0RE_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_09 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RA0LD_1RA1LE_1LF1LG_0RF0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LA0RD_1LA1RE_1RF1RG_0LF0RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_10 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RE0LD_0LB---_1LF0RE_1LG0LA_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LE0RD_0RB---_1RF0LE_1RG0RA_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_11 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RG0LD_0LE1LC_1LF1LD_1LC---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LG0RD_0RE1RC_1RF1RD_1RC---_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_12 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RG1RD_1LE1LB_1LA0LF_0LD1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LG1LD_1RE1RB_1RA0RF_0RD1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_13 : ~halts (TM_from_str "1RB0RB_1LC0RD_---0RD_0LE1LD_1RF0LF_1RG1LC_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_---0LD_0RE1RD_1LF0RF_1LG1RC_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_14 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LA0LD_1RE0LE_1RF0LG_0LA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RA0RD_1LE0RE_1LF0RG_0RA0RB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_15 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LA0RD_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RA0LD_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_16 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LG1LD_1RE0RG_---1RF_0LA1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RG1RD_1LE0LG_---1LF_0RA1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_17 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LD0LC_0LE0LB_0RF1LG_1RA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RD0RC_0RE0RB_0LF1RG_1LA1RB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_18 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF0LD_1LE1LG_0RA---_1LG1LF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RF0RD_1RE1RG_0LA---_1RG1RF_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_19 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF1LD_1RE0LC_---0LF_0LA1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RF1RD_1LE0RC_---0RF_0RA1LG_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_20 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF1LD_1RE0LC_---0RA_1RF1LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RF1RD_1LE0RC_---0LA_1LF1RG_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_21 : ~halts (TM_from_str "1RB0RB_1LC0RD_1RA0LB_1RE0LD_0RC1LF_1LA1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1LA0RB_1LE0RD_0LC1RF_1RA1RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_22 : ~halts (TM_from_str "1RB0RB_1LC0RD_1RD0LC_1RE0LE_0LG0RF_1RG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1LD0RC_1LE0RE_0RG0LF_1LG---_1LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_526_23 : ~halts (TM_from_str "1RB0RB_1LC0RE_---0LD_1RE1LD_1RF0LF_1RA0LG_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_---0RD_1LE1RD_1LF0RF_1LA0RG_1LG1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_526_24 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LA0LD_0LE1RG_1LA1RF_0RG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0RA0RD_0RE1LG_1RA1LF_0LG1LA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
