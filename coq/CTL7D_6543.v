(* CTL7D_6543.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6543) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RA_1LE1RF_0LA1LE_0LA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LA_1RE1LF_0RA1RE_0RA0LG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6543_01 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RF0LD_1LE1LD_1RF---_0RA1RA_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LF0RD_1RE1RD_1LF---_0LA1LA_1RG1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6543_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LE1RE_0RG1LF_1LC---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1RA_1RE1LE_0LG1RF_1RC---_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_03 : ~halts (TM_from_str "1RB0LG_1LC1RB_---0RD_0RG1RE_1RF0RD_0LA0RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---0LD_0LG1LE_1LF0LD_0RA0LC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_04 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LA_1LE0RE_1LF1RF_1LC1RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RA_1RE0LE_1RF1LF_1RC1LA_0LB0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6543_05 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0LG_0LE1LC_1LF1LD_1RA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0RG_0RE1RC_1RF1RD_1LA0RE_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_06 : ~halts (TM_from_str "1RB0RC_0RC1RB_1RD1RA_1RE0LG_1LF---_0LG1LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_1LD1LA_1LE0RG_1RF---_0RG1RF_0LB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_07 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE---_0LB1RG_1LB1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE---_0RB1LG_1RB1LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_08 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RE0RD_---0LE_1LF1RG_0LB0LE_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LE0LD_---0RE_1RF1LG_0RB0RE_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_09 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RE0RD_---0LE_1LF1RG_0LB0LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LE0LD_---0RE_1RF1LG_0RB0RE_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_10 : ~halts (TM_from_str "1RB0RD_1LC0LE_0RA0RD_1RE0LE_1LF1RG_0LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_0LA0LD_1LE0RE_1RF1LG_0RB0RE_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_11 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD0LE_0RF0LE_1RF0LC_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_1RD0RE_0LF0RE_1LF0RC_1LA1LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6543_12 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD0RF_0RE0LE_1LD1LA_1LE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD0LF_0LE0RE_1RD1RA_1RE0LG_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_13 : ~halts (TM_from_str "1RB0RE_1LB0LC_1LD1LC_1RA1RB_0RF1RD_1RG1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1RD1RC_1LA1LB_0LF1LD_1LG1RG_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6543_14 : ~halts (TM_from_str "1RB0RE_1LC---_0RD0LD_1LE0LF_1RA1RF_0RG0RF_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0LD0RD_1RE0RF_1LA1LF_0LG0LF_1RB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_15 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RE1RD_0RF0LA_0LF1RC_1LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LE1LD_0LF0RA_0RF1LC_1RB0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_16 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RE1RG_1LD0LB_1RD---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1LE1LG_1RD0RB_1LD---_0LB1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_17 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD0LB_0LA1RE_1RF---_0RG0RC_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LD0RB_0RA1LE_1LF---_0LG0LC_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_18 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RA0RD_0RG0LE_1LF1RC_0LD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LA0LD_0LG0RE_1RF1LC_0RD0RE_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_19 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RD0LB_0LA1RE_1RF---_0RG0RC_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LD0RB_0RA1LE_1LF---_0LG0LC_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_20 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RA_1RB1LE_1LC1LB_0RG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LA_1LB1RE_1RC1RB_0LG0LB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6543_21 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RD_1LB0RA_1LF0LC_0RD0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD1LD_1RB0LA_1RF0RC_0LD0RB_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6543_22 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD---_0LE1LD_0RA1RC_1LG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_0RD---_0RE1RD_0LA1LC_1RG1LF_1LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_23 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RA0RD_---0LE_1LF1RC_0LB0LE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LA0LD_---0RE_1RF1LC_0RB0RE_1LE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6543_24 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RA0RD_---0LE_1LF1RC_0LB0LE_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LA0LD_---0RE_1RF1LC_0RB0RE_1LE1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
