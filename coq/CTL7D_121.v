(* CTL7D_121.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 121) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_00 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD1LD_0RE0LE_1LF0LA_0LB---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD1RD_0LE0RE_1RF0RA_0RB---_1RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_01 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD1LD_0RE0LE_1LF0LA_0LB---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD1RD_0LE0RE_1RF0RA_0RB---_1RB1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_02 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_1LB1RB_1LE0LF_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_0LD0RE_1RB1LB_1RE0RF_1LA1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_03 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0LE_1LB1RB_1LE0LF_1RD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_0LD0RE_1RB1LB_1RE0RF_1LD1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_04 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RA_1LE1RC_1LC0LF_---0RG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RA0LA_1RE1LC_1RC0RF_---0LG_0RG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_05 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD0RG_1LE0LG_---0LF_0RB0LA_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD0LG_1RE0RG_---0RF_0LB0RA_0LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_06 : ~halts (TM_from_str "1RB1LA_0RC1RD_1RD0LG_1LE0RE_1LF1RE_---0LA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1LD0RG_1RE0LE_1RF1LE_---0RA_0RC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_07 : ~halts (TM_from_str "1RB1LA_0RC1RD_1RD0LG_1RE0RE_1LF1RE_---0LA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1LD0RG_1LE0LE_1RF1LE_---0RA_0RC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_08 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_1LC0LA_1RF0RA_0RG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RD_1RC0RA_1LF0LA_0LG---_0LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_09 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LG_1LE---_1LF0LE_0LA0RE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1LD0RG_1RE---_1RF0RE_0RA0LE_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_10 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_0LE1RD_0LF0RG_0LA0LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---0LD_0RE1LD_0RF0LG_0RA0RG_1RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_11 : ~halts (TM_from_str "1RB1LA_1LC0LD_0RA0LB_1RG1RE_0RF---_1RD0LC_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RD_0LA0RB_1LG1LE_0LF---_1LD0RC_1RF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_12 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RA0LB_0LF1RE_0RD1RF_0RG1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RD_1LA0RB_0RF1LE_0LD1LF_0LG1RC_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC0RD_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC0LD_0RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC0LD_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_121_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LC1LD_1LE0LG_1RF1RG_---0RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RC1RD_1RE0RG_1LF1LG_---0LE_0LB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LE0LD_0LC0LE_1RE1RF_0RG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RE0RD_0RC0RE_1LE1LF_0LG0RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_17 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LE0LD_0LC0RD_1RE1RF_0RG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RE0RD_0RC0LD_1LE1LF_0LG0RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_18 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RC0LD_0LE1RE_1RF1LG_1RC0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LC0RD_0RE1LE_1LF1RG_1LC0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_121_19 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE0LD_1LC1LF_1LA1RC_0LC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE0RD_1RC1RF_1RA1LC_0RC0RG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_121_20 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE0LD_1LE1RG_0LF0LG_1RC---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE0RD_1RE1LG_0RF0RG_1LC---_1LG0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_21 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE1LG_0LB1LE_1LD1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE1RG_0RB1RE_1RD1LC_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_22 : ~halts (TM_from_str "1RB1LA_1LC0RC_1LG1RD_1RA1RE_0RF0LA_0RG0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1RG1LD_1LA1LE_0LF0RA_0LG0RG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_121_23 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_0LE0LF_1RD1RF_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_0RE0RF_1LD1LF_1LA1RG_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_121_24 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_1RA1LF_0LC0RG_---0LA_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_1LA1RF_0RC0LG_---0RA_1RB1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
