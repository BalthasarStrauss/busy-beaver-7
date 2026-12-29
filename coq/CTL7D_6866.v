(* CTL7D_6866.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6866) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_00 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_0LC0LB_1LB0RF_0RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LE0RD_0RC0RB_1RB0LF_0LA1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6866_01 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LB1RD_---1RE_1RF0LA_0RG0RF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0RB1LD_---1LE_1LF0RA_0LG0LF_1RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_02 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LC1RD_---1RE_1RF0LA_0RG0RF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RC1LD_---1LE_1LF0RA_0LG0LF_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6866_03 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD1LF_1RE0RA_1LB0RC_---0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD1RF_1LE0LA_1RB0LC_---0RG_1RD0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_04 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD---_1RE0RA_1LB0RC_0LG1LF_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD---_1LE0LA_1RB0LC_0RG1RF_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_05 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RC_1RE0RA_1LB---_0LG1LF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LC_1LE0LA_1RB---_0RG1RF_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_06 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LD0LE_0RG0RE_1LD1LF_1LC0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1RD0RE_0LG0LE_1RD1RF_1RC0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_07 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RA_---0LE_1RF1LA_0RG1LC_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LA_---0RE_1LF1RA_0LG1RC_0LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6866_08 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD---_0RE0LF_1LA0RG_0LF0LA_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD---_0LE0RF_1RA0LG_0RF0RA_1LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_09 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD0RB_1LE1RF_0LG1LC_1LF0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RG_1LD0LB_1RE1LF_0RG1RC_1RF0LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_10 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6866_11 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LF_1LA1LC_1LD0RE_0LG---_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RF_1RA1RC_1RD0LE_0RG---_1LC0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6866_12 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LD1LB_1RE0LA_---0RF_0RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1RD1RB_1LE0RA_---0LF_0LA1LG_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6866_13 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LD1LB_1RE0LA_1LD0RF_0RA---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_1RD1RB_1LE0RA_1RD0LF_0LA---_0LA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_14 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RE_1LE0LG_1RA1LF_1RE0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LE_1RE0RG_1LA1RF_1LE0LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_15 : ~halts (TM_from_str "1RB0LC_0RC0LF_0LD0RE_1LE0LG_1RA1LF_0RD0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_0RD0LE_1RE0RG_1LA1RF_0LD0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6866_16 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD0LE_0LE1RF_1LA1LD_0RC1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1LD0RE_0RE1LF_1RA1RD_0LC1LG_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_17 : ~halts (TM_from_str "1RB0LC_0RC1LF_0LD0RD_1LE0LG_0RF1LC_0LE1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0RD0LD_1RE0RG_0LF1RC_0RE1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_18 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0LE_0LA1RA_1RF1LA_1RG---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD0RE_0RA1LA_1LF1RA_1LG---_0LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6866_19 : ~halts (TM_from_str "1RB0LC_1LA0LC_0LD1LG_1RE---_0RE1RF_1LC0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RC_0RD1RG_1LE---_0LE1LF_1RC0RA_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_20 : ~halts (TM_from_str "1RB0LC_1LA0RA_0LD---_1LB1LE_1RF0LG_0RA1RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_0RD---_1RB1RE_1LF0RG_0LA1LG_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_21 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB---_1LC0RE_1LF0LB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB---_1RC0LE_1RF0RB_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_22 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB---_1LC0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB---_1RC0LE_1RF0RB_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6866_23 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_0LE1RF_1LA1LD_0RC0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RE_0RE1LF_1RA1RD_0LC0RG_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6866_24 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RF_---1LF_0RG1RB_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LF_---1RF_0LG1LB_1LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
