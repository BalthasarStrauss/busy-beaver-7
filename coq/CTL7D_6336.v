(* CTL7D_6336.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6336) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6336_00 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RC_1LE0RF_0RA1LB_1RG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LC_1RE0LF_0LA1RB_1LG1LA_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_01 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD0LF_1LA1LE_1LG0LD_---1RB_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD0RF_1RA1RE_1RG0RD_---1LB_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_02 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD---_1RE0RD_0RF0LE_1LF1LG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD---_1LE0LD_0LF0RE_1RF1RG_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LB0LD_1RD1RA_0RF1RA_1LB0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RB0RD_1LD1LA_0LF1LA_1RB0LF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_1LE0LD_1RF1LD_1RA0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_1RE0RD_1LF1RD_1LA0LA_---1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1LG_1LE0RF_0LE1LC_1RC---_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_0LD1RG_1RE0LF_0RE1RC_1LC---_1LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RF_1LG1RA_0LD1LB_1LE0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0LF_1RG1LA_0RD1RB_1RE0LC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_07 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0LE_---1LC_0RF1LE_1RA1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD0RE_---1RC_0LF1RE_1LA1LG_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_08 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG0LD_1LA1LF_1RD0RE_---1RA_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RG0RD_1RA1RF_1LD0LE_---1LA_0RB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6336_09 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0RC_1LE1LA_0LE0RF_1LA0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0LC_1RE1RA_0RE0LF_1RA0LD_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_10 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_0LE0RD_0RF---_1RG1RB_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_0RE0LD_0LF---_1LG1LB_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_11 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RD0RA_---1RE_1LF1RC_0RE1LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1LD0LA_---1LE_1RF1LC_0LE1RG_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_12 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LB_1LE0RG_0RA0LF_0RE0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD0RB_1RE0LG_0LA0RF_0LE0RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_13 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LD0RF_0LG1LE_0LF0LA_1RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RD0LF_0RG1RE_0RF0RA_1LB1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_14 : ~halts (TM_from_str "1RB1LD_1LC1LA_0LF1RA_1LG1RE_0RB0RE_0LC1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0RF1LA_1RG1LE_0LB0LE_0RC1LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_1LA1RB_1LG---_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0RE_1RF0RA_1RA1LB_1RG---_1RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LD_0LE1RB_0LF0RF_0LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA1RD_0RE1LB_0RF0LF_0RC1RG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_17 : ~halts (TM_from_str "1RB1LE_1LC0LG_---0LD_0RE1LB_1LD1RF_1RE1RA_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_---0RD_0LE1RB_1RD1LF_1LE1LA_0RD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_18 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1LB_0LD1RA_0RC0RE_1LG1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD1RB_0RD1LA_0LC0LE_1RG1RA_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_19 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LD1RE_0LD1RE_1RF---_0RB0RG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1RD1LE_0RD1LE_1LF---_0LB0LG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_20 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LA1LB_0RF0LE_0RF0LB_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RD_1RA1RB_0LF0RE_0LF0RB_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_21 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1LC_1RE0LD_0LA0RF_0RE0LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD1RC_1LE0RD_0RA0LF_0LE0RG_1RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_22 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RE_1RE0LD_0LA0RG_0RB0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0LE_1LE0RD_0RA0LG_0LB0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_23 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB0RB_1LA1LE_0LF---_1LG0RB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RB0LB_1RA1RE_0RF---_1RG0LB_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6336_24 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0LB_0RE1RF_1LE0LF_1RC0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD0RB_0LE1LF_1RE0RF_1LC0RG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
