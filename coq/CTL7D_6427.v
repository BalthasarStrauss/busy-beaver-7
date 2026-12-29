(* CTL7D_6427.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6427) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_00 : ~halts (TM_from_str "1RB0RB_0LC0LD_---1LA_1RF1LE_0RF0LB_1RG0LD_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RD_---1RA_1LF1RE_0LF0RB_1LG0RD_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_01 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LC1RA_1LF0RE_0RB0RE_1LG1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RC1LA_1RF0LE_0LB0LE_1RG1RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_02 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_1RA0LC_0RC0LF_0LG1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_1LA0RC_0LC0RF_0RG1LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_03 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_1LE1LG_1RF1LB_---0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_1RE1RG_1LF1RB_---0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_04 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RF0RA_1LE1RA_1LB1LG_1LB1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1LF0LA_1RE1LA_1RB1RG_1RB1RD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_05 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LC1RA_0RE---_0RB0RE_1LG1LE_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0RC1LA_0LE---_0LB0LE_1RG1RE_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_06 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_1LE0RA_1LC0LF_1LE0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LD_1RA0RB_1RE0LA_1RC0RF_1RE0RG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6427_07 : ~halts (TM_from_str "1RB0RE_0RC0RB_0RD1LG_1LE1RF_0LE1RC_0LF1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_0LD1RG_1RE1LF_0RE1LC_0RF1RA_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_08 : ~halts (TM_from_str "1RB0RF_0RC1LE_0RD---_0RE0RB_0RF1LA_1LG0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_0LD---_0LE0LB_0LF1RA_1RG0RB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LC_0RE1LA_0RB---_0RG1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0RC_0LE1RA_0LB---_0LG1RF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_10 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RA_1LE1LD_0RA0LE_0RG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD1LA_1RE1RD_0LA0RE_0LG1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6427_11 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LB_1LE---_0RB0LF_1LF1LA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RB_1RE---_0LB0RF_1RF1RA_1RE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_0RE1LC_0RF1RE_0LB1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RD_0LE1RC_0LF1LE_0RB1LA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_13 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LC_0LB0RE_1RF---_0RG1RE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LD0RC_0RB0LE_1LF---_0LG1LE_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_14 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_0RF0LE_1LA0LG_1RB0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_0LF0RE_1RA0RG_1LB0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6427_15 : ~halts (TM_from_str "1RB1LB_1LC0RD_---0RD_1RE1RD_1LF1LA_0RD0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_---0LD_1LE1LD_1RF1RA_0LD0RG_0RA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_16 : ~halts (TM_from_str "1RB1LB_1LC1RC_1LE0LD_1LA0RF_0RF1LA_1RB0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_1RE0RD_1RA0LF_0LF1RA_1LB0LG_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_17 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LF_1RE---_0LE1RA_1LF0LG_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RF_1LE---_0RE1LA_1RF0RG_0LD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_18 : ~halts (TM_from_str "1RB1LC_1RC0LG_0RD0RB_1RE0LD_0LF1LG_---1LE_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_0LD0LB_1LE0RD_0RF1RG_---1RE_1RA1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_19 : ~halts (TM_from_str "1RB1LD_0RC0RF_0LD---_1LE0RG_0RG0LF_1LA1LC_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_0RD---_1RE0LG_0LG0RF_1RA1RC_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_20 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD1RG_1LE---_1LG1LF_0RB0LE_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD1LG_1RE---_1RG1RF_0LB0RE_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_21 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA0RG_1LE0LE_0RF1LA_1RC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA0LG_1RE0RE_0LF1RA_1LC---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_22 : ~halts (TM_from_str "1RB1LD_1RC---_0LD0RE_1LG0RE_1RF0RE_1LA1RE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RD0LE_1RG0LE_1LF0LE_1RA1LE_0RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_23 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RA_1LE0LD_0RF0RG_---0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LA_1RE0RD_0LF0LG_---0LG_1LD0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6427_24 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD1LG_0RE0RB_0RF1LB_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD1RG_0LE0LB_0LF1RB_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
