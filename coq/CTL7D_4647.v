(* CTL7D_4647.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4647) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_00 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD---_1LE1RD_1LF0LD_1RG0LF_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD---_1RE1LD_1RF0RD_1LG0RF_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LA1LD_0RA1LE_---0LC_1LD0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0RA1RD_0LA1RE_---0RC_1RD0RG_1RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD1LD_1LE1LG_1LF1LE_1RA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RD1RD_1RE1RG_1RF1RE_1LA0RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_03 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LF1LD_1RA1RE_1LC0RE_0LC1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1RF1RD_1LA1LE_1RC0LE_0RC1LC_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_04 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE1RG_0RE1LF_1LE0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE1LG_0LE1RF_1RE0RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_05 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LF1LD_0RA0LC_1RA0LD_1RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1RF1RD_0LA0RC_1LA0RD_1LG0LB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_06 : ~halts (TM_from_str "1RB1RC_0LC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_07 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1LD_1LE0LC_1LF1LG_0RA0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LF1RD_1RE0RC_1RF1RG_0LA0RG_1RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_08 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RD0LB_0RE1RC_1LE1LF_0RA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RB_1LD0RB_0LE1LC_1RE1RF_0LA1RG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_09 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA0RF_0LE1RA_1LB1LE_1RG1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RD_1RA0LF_0RE1LA_1RB1RE_1LG1LC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_10 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RE1RA_0LE---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LE1LA_0RE---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_11 : ~halts (TM_from_str "1RB1RE_0LC---_1RA1LD_1LC0LF_0RG1RA_1LC1LC_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LA1RD_1RC0RF_0LG1LA_1RC1RC_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_12 : ~halts (TM_from_str "1RB1RE_0LC1RD_1LG1LA_0RE---_1LF1RG_0LC1LC_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LD_1RG1RA_0LE---_1RF1LG_0RC1RC_1RE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_13 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD1RG_0LA1LE_1LF0RA_---1LD_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RB_1RD1LG_0RA1RE_1RF0LA_---1RD_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4647_14 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LD0LB_0RE---_1RA1RC_1LG0RE_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0RD0RB_0LE---_1LA1LC_1RG0LE_1RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_15 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LB1LD_1RA1LG_1RA0LF_0RE1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RB1RD_1LA1RG_1LA0RF_0LE1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_16 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RA1RF_0RC1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LA1LF_0LC1LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_17 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_1LE1LD_0RF0LG_0RB1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD0RC_1RE1RD_0LF0RG_0LB1LF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4647_18 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0LE_0LE1LF_1RG1LC_1LE1LD_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0RE_0RE1RF_1LG1RC_1RE1RD_0LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_19 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LD1LC_1RE0LD_1RA1LF_0RD0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1RD1RC_1LE0RD_1LA1RF_0LD0LD_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_20 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LD1LC_1RE0LD_1RA1RA_1LA0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1RD1RC_1LE0RD_1LA1LA_1RA0LD_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LC0LE_0RF0RG_1RA1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0RC0RE_0LF0LG_1LA1LE_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_22 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1RD1RA_1LB0RE_---1RG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RB0RD_1LD1LA_1RB0LE_---1LG_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_23 : ~halts (TM_from_str "1RB1RF_1LC0RG_---1LD_1RE1LB_0RF1LE_1RA0LE_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---1RD_1LE1RB_0LF1RE_1LA0RE_1RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4647_24 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RE1LD_1RB1LE_0LG0RA_1RA0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LE1RD_1LB1RE_0RG0LA_1LA0RB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
