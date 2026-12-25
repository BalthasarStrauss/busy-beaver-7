(* CTL7D_871.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 871) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_00 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_1RF0LA_0RD0RA_0RG1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_1LF0RA_0LD0LA_0LG1RC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_01 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_1RF0LA_0RD0RA_0RG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_1LF0RA_0LD0LA_0LG1LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_02 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD1LA_1RE1RF_1LC1RF_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD1RA_1LE1LF_1RC1LF_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_03 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD1LD_1RE0RC_1RF0RB_1LG0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD1RD_1LE0LC_1LF0LB_1RG0LG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_04 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD1RA_1RE1RF_1LC1RF_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD1LA_1LE1LF_1RC1LF_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_05 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LD1RD_1LE0RE_0RF0LA_1RG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_0RD1LD_1RE0LE_0LF0RA_1LG0RA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_871_06 : ~halts (TM_from_str "1RB1LA_1RC0LC_0RD1RE_0LE1LD_1LF0RF_1RG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_0LD1LE_0RE1RD_1RF0LF_1LG0RA_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_07 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0LE_1RG0LA_0LF0LC_0LD1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0RE_1LG0RA_0RF0RC_0RD1LF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_08 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RG_1RA0LE_1RF1LE_---0LA_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LG_1LA0RE_1LF1RE_---0RA_0RD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_09 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD1RF_1LE0LD_1LA0LD_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD1LF_1RE0RD_1RA0RD_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_871_10 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RC_1LF0LE_0RF1LD_1LG0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA0LC_1RF0RE_0LF1RD_1RG0LD_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_871_11 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RF_0LF0LE_0RD1LB_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA0LF_0RF0RE_0LD1RB_1LA1LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_12 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RF_1RE1LD_---1RF_0LG0LA_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA0LF_1LE1RD_---1LF_0RG0RA_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_13 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1LD_1RE1LC_---0RF_1RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA1RD_1LE1RC_---0LF_1LB1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_14 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1RE_1LA1LB_0RF---_1RC1RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA1LE_1RA1RB_0LF---_1LC1LG_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_15 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1RG_0LE1LD_1RF1LE_0RB1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA1LG_0RE1RD_1LF1RE_0LB1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_16 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1RG_0RF0LE_1RD1LA_0RC---_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA1LG_0LF0RE_1LD1RA_0LC---_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_17 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1RG_0RF0LE_1RD1RC_0RC---_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA1LG_0LF0RE_1LD1LC_0LC---_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_871_18 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LD0RE_---1RE_1LF0RG_1RG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RD0LE_---1LE_1RF0LG_1LG0RA_1LD1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_19 : ~halts (TM_from_str "1RB1LA_1RC0LD_0RD0RB_1LE0RG_1RF0LE_0LA1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0LD0LB_1RE0LG_1LF0RE_0RA1RF_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_871_20 : ~halts (TM_from_str "1RB1LA_1RC0LD_0RD0RG_1RE1LB_0RF---_1LF1LG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0LD0LG_1LE1RB_0LF---_1RF1RG_0LB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_21 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LC1RD_0RG1LE_1RE0LF_1LB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RC1LD_0LG1RE_1LE0RF_1RB1RD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_22 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LD0RA_0LF1LE_1RC1LD_1RF0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RD0LA_0RF1RE_1LC1RD_1LF0RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_871_23 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RF_1LA1LE_1LB1LG_---0RA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1LD0LF_1RA1RE_1RB1RG_---0LA_0LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_871_24 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RG_1LE0LE_1LG0LF_---1RE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1LD0LG_1RE0RE_1RG0RF_---1LE_1LC0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
