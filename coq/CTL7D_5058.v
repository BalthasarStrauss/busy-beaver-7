(* CTL7D_5058.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5058) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_---1LD_1RE1LA_1LG1RA_1LA0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_---1RD_1LE1RA_1RG1LA_1RA0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_01 : ~halts (TM_from_str "1RB0LF_0LC0RA_---1LD_1RE1LA_1LG1RA_1LA0LE_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_---1RD_1LE1RA_1RG1LA_1RA0RE_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_02 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA0RD_1RE1RG_1LF0LD_1LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA0LD_1LE1LG_1RF0RD_1RA0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_03 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_1RE---_1LF1RG_1LA0LA_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_1LE---_1RF1LG_1RA0RA_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_04 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LD1LC_0LE0LA_0RE1LF_0LG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1RD1RC_0RE0RA_0LE1RF_0RG---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_05 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD1LA_0RE0LB_0LA1RC_1RF1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_0LD1RA_0LE0RB_0RA1LC_1LF1RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_06 : ~halts (TM_from_str "1RB0LF_0LC1LB_1LD1LA_1RE1LD_0LB0RD_1LG0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1RD1RA_1LE1RD_0RB0LD_1RG0RD_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_07 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LD1LC_1RE0LE_1RA0LG_1LC0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_0RD1RC_1LE0RE_1LA0RG_1RC0LD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_08 : ~halts (TM_from_str "1RB0LF_0LC1RD_0RB1LD_0RE1LG_1LF1RE_1LC1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_0LB1RD_0LE1RG_1RF1LE_1RC1RA_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_09 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD0LA_0LE1RG_1LB1LE_1LE1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_1LD0RA_0RE1LG_1RB1RE_1RE1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_10 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LC0RD_---1LE_0LF0LF_1LA0LA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RC0LD_---1RE_0RF0RF_1RA0RA_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_11 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD0RD_1LE0LG_1LA0LD_---0RA_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0RD0LD_1RE0RG_1RA0RD_---0LA_0LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_12 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC1LD_0RE1LG_---1RB_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC1RD_0LE1RG_---1LB_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_13 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0LG_1LB---_1LA0RA_1LC1LE_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0RG_1RB---_1RA0LA_1RC1RE_1LA1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5058_14 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD1RA_1LE1RG_1LA0LD_0RB1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1LD1LA_1RE1LG_1RA0RD_0LB1LB_1RE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_15 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0LA_0LE---_1RA1LE_1RE1LC_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0RA_0RE---_1LA1RE_1LE1RC_1LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_16 : ~halts (TM_from_str "1RB0LF_1LC0LF_0LD0LC_0RE1RA_1RE0RA_1LG1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RF_0RD0RC_0LE1LA_1LE0LA_1RG1RB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5058_17 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0LC_1RE0LA_1LA1RF_1LG0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD0RC_1LE0RA_1RA1LF_1RG0LE_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_18 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LG0LD_0LE0LD_1RE1LF_---0RB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RG0RD_0RE0RD_1LE1RF_---0LB_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_19 : ~halts (TM_from_str "1RB0LF_1LC0RC_1LF0LD_0RE1LE_0LB---_1RG0LC_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1RF0RD_0LE1RE_0RB---_1LG0RC_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_20 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LE0LD_1LC0LA_0RA0LG_1RE---_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RE0RD_1RC0RA_0LA0RG_1LE---_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5058_21 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LE1LF_1RF0LG_0RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA0RD_1RE1RF_1LF0RG_0LC0LE_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_22 : ~halts (TM_from_str "1RB0LF_1LC0RG_---0LD_1RE1LD_1RE1RA_1LD1LA_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---0RD_1LE1RD_1LE1LA_1RD1RA_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_23 : ~halts (TM_from_str "1RB0LF_1LC1RA_---0LD_1LA1LE_0LB1LD_0LG0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_---0RD_1RA1RE_0RB1RD_0RG0LG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5058_24 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE0RB_0RC0RB_0LA0LB_1LG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE0LB_0LC0LB_0RA0RB_1RG---_1RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
