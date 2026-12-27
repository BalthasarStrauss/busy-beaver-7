(* CTL7D_4784.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4784) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_00 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LD1LC_0LE1RG_1RA0LG_---0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1RD1RC_0RE1LG_1LA0RG_---0LG_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_01 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RE1LD_0RB0RE_1RF1RF_0LC1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_1LE1RD_0LB0LE_1LF1LF_0RC1LA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_02 : ~halts (TM_from_str "1RB0RG_0LC1LF_0RD1LB_1RE1RA_0RF1RE_1LB1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RF_0LD1RB_1LE1LA_0LF1LE_1RB1RC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_03 : ~halts (TM_from_str "1RB0RG_0LC1RB_0LD1LC_1RE0LE_1RF1LG_1LB1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LB_0RD1RC_1LE0RE_1LF1RG_1RB1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_04 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1RE_1RC1LA_1LF1RA_1RG0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD1LE_1LC1RA_1RF1LA_1LG0RF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_05 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RA_1LB0LA_0LF1LE_0LD1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LA_1RB0RA_0RF1RE_0RD1LG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_06 : ~halts (TM_from_str "1RB0RG_0RC1RB_1RD0RF_1LE1RA_1LF0LF_1LC0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1LD0LF_1RE1LA_1RF0RF_1RC0RE_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_07 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_1RE0LG_1RF0RC_1LD1RA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LE1RD_1LE0RG_1LF0LC_1RD1LA_0RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_08 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LD1RD_0RA1LB_0RF1RD_1LC---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0RD1LD_0LA1RB_0LF1LD_1RC---_1LE0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_09 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LD1RD_0RA1LB_0RF1RD_1LC---_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0RD1LD_0LA1RB_0LF1LD_1RC---_1LE0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RD1LB_1RE0LE_1LC1RA_1LB0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LD1RB_1LE0RE_1RC1LA_1RB0LC_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF1LD_0LE---_0RB1LB_1LG0LE_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RF1RD_0RE---_0LB1RB_1RG0RE_1LB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RG0LD_1RE1RG_1RF0LC_0RA1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_0LG0RD_1LE1LG_1LF0RC_0LA1RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4784_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA1LA_1RC1RE_0LF---_1LG1RD_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LA1RA_1LC1LE_0RF---_1RG1LD_0LC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_0RE0LC_0LB0LE_1RA0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LF0RD_0LE0RC_0RB0RE_1LA0LC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_15 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RE0LC_1RF0LC_0RA1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LF0RD_1LE0RC_1LF0RC_0LA1RC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_16 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0RD_1RA1LB_1LF1RE_---0LC_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD0LD_1LA1RB_1RF1LE_---0RC_1LC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4784_17 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LD_0RB1LE_0LA0LC_1RD1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LD0RD_0LB1RE_0RA0RC_1LD1LA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4784_18 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD0LC_1RE0LA_0RG1RF_1RE---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_1RD0RC_1LE0RA_0LG1LF_1LE---_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_19 : ~halts (TM_from_str "1RB0RG_1LC1LC_0LD0LC_0RE0LB_1RF1RC_0RA1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_0RD0RC_0LE0RB_1LF1LC_0LA1LD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_20 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RA1LD_0RE0LE_---1LF_1LC0LC_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_1LA1RD_0LE0RE_---1RF_1RC0RC_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_21 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RA0LD_1RE0LG_1RF0RD_---1RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LA0RD_1LE0RG_1LF0LD_---1LG_1RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_22 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LD_1RA0LC_0RF1RB_0LD1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RD_1LA0RC_0LF1LB_0RD1LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_23 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LC_0LE1LD_1RA1LF_1LD0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD0RC_0RE1RD_1LA1RF_1RD0LD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4784_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LC_0LE1LD_1RA1LF_1RD0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD0RC_0RE1RD_1LA1RF_1LD0RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
