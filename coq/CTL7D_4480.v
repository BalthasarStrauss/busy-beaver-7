(* CTL7D_4480.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4480) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LA1RD_1LC0LD_0RE0RF_1LG0LC_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RA1LD_1RC0RD_0LE0LF_1RG0RC_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_01 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RG_1LD0LE_1LF0LD_0LA1LE_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD0LG_1RD0RE_1RF0RD_0RA1RE_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_02 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RG_1LD0LE_1LF1LE_0LA1RE_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD1LG_1RD0RE_1RF1RE_0RA1LE_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_03 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LF_0LD1LE_1RF1LA_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RF_0RD1RE_1LF1RA_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4480_04 : ~halts (TM_from_str "1RB---_1LC0LB_1RF1LD_0LE1RE_0LC0RD_1RG1RD_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LF1RD_0RE1LE_0RC0LD_1LG1LD_0LF1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_05 : ~halts (TM_from_str "1RB---_1LC0LC_1RA1RD_0RE1LB_1RF0LG_1RB1RE_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LA1LD_0LE1RB_1LF0RG_1LB1LE_1RE0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_06 : ~halts (TM_from_str "1RB---_1LC1RG_0RG1LD_0RE0LE_0LE1LF_1LA0LF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LG1RD_0LE0RE_0RE1RF_1RA0RF_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_07 : ~halts (TM_from_str "1RB0LA_0LC0LE_0RB0RD_1LE1LC_0LF1LA_1RG---_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_0LB0LD_1RE1RC_0RF1RA_1LG---_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_08 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LF0LD_1RE0LG_0RE1RC_---1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RF0RD_1LE0RG_0LE1LC_---1RA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4480_09 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LB_1RE1RF_1LC0LD_0RF0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RB_1LE1LF_1RC0RD_0LF0LG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_10 : ~halts (TM_from_str "1RB0LB_0LC0LG_---1RD_1RE0LA_1RF1RB_1LD0RD_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RG_---1LD_1LE0RA_1LF1LB_1RD0LD_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4480_11 : ~halts (TM_from_str "1RB0LB_1LC0LB_0LD0RA_1RE---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_0RD0LA_1LE---_0LE0LF_1RG0RC_0RG1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4480_12 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD0RG_0LE1LD_1RA0LC_0RA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD0LG_0RE1RD_1LA0RC_0LA0LE_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_13 : ~halts (TM_from_str "1RB0LC_1LC0LE_1RD1LD_0LB1RA_0LC0RF_0RF1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_1LD1RD_0RB1LA_0RC0LF_0LF1LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_14 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RF_0LE1LD_0RC1LG_1RG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA0LF_0RE1RD_0LC1RG_1LG1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_15 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RG_0LD1LE_0LF0LE_0RC---_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA0LG_0RD1RE_0RF0RE_0LC---_1RF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_16 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RG0LD_1RE---_0LE1LF_0LC0LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LG0RD_1LE---_0RE1RF_0RC0RF_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LD1LC_1LA1RE_0RF1RD_---1LG_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RD1RC_1RA1LE_0LF1LD_---1RG_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_18 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LF1LA_0RD1RE_0RB---_0LA0LG_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RF1RA_0LD1LE_0LB---_0RA0RG_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4480_19 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0LG_1RA1LE_0LC0LE_1LD0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0RG_1LA1RE_0RC0RE_1RD0LD_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_20 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RF0RD_0LE0LD_0RF---_1LA0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LF0LD_0RE0RD_0LF---_1RA0LB_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_21 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD1LA_---0LE_1LE0LF_0LG1LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RG_0RD1RA_---0RE_1RE0RF_0RG1RF_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_22 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LA0LD_0LF1LE_1RC0LE_1RG---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RA0RD_0RF1RE_1LC0RE_1LG---_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_23 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LG1LD_1LE---_1RF0LC_0RA0LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RG1RD_1RE---_1LF0RC_0LA0RG_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4480_24 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD0RF_1LE0LD_0LF0LD_0RF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1RD0LF_1RE0RD_0RF0RD_0LF1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
