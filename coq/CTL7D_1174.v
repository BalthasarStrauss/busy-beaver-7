(* CTL7D_1174.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1174) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_00 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LF_1LE1LD_0RC0LC_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RF_1RE1RD_0LC0RC_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_01 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LG_1LE1LD_1RF0LC_1RB0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RG_1RE1RD_1LF0RC_1LB0LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_02 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LG_1LE1LD_1RF0RG_0LC0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RG_1RE1RD_1LF0LG_0RC0LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_03 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LG_1LF0RE_1RG1LC_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RG_1RF0LE_1LG1RC_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_04 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD0LC_1RE---_1RF0RF_0LG0RA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1LD0RC_1LE---_1LF0LF_0RG0LA_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_05 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LD0LG_1RA1RE_1LF0LC_0LA1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0RD0RG_1LA1LE_1RF0RC_0RA1RF_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_06 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LD0RA_1LE1LD_1RC1LF_---0LG_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0RD0LA_1RE1RD_1LC1RF_---0RG_0RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_07 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LD0RA_1LE1LD_1RC1LF_---0LG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0RD0LA_1RE1RD_1LC1RF_---0RG_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_08 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD0RF_1LA0LF_1RF0LA_0LB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD0LF_1RA0RF_1LF0RA_0RB1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_09 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD1RC_1LA1RF_0LA1LA_1RG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD1LC_1RA1LF_0RA1RA_1LG0LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_10 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RB_---1RE_1LF0LA_1RE1LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LB_---1LE_1RF0RA_1LE1RG_1LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_11 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RB_1RA0LA_0LF0LG_1RC0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LB_1LA0RA_0RF0RG_1LC0RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1174_12 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RG_1RF0LE_1LB1LA_---1LE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LG_1LF0RE_1RB1RA_---1RE_1LC0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_13 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RA_0LE0LD_1LF1LA_1RG---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD1LA_0RE0RD_1RF1RA_1LG---_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_14 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RF_1RA0LE_---1LB_0RG0LA_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD1LF_1LA0RE_---1RB_0LG0RA_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_15 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RF_1LE0RA_1LA0LD_0RG0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_0LD1LF_1RE0LA_1RA0RD_0LG0RC_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_16 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RF_1LE0RA_1LA0LD_0RG0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_0LD1LF_1RE0LA_1RA0RD_0LG0LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_17 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RF_1LE0RA_1LA0LD_1LC0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_0LD1LF_1RE0LA_1RA0RD_1RC0LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_18 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RF_1LE1LA_0LA0LD_0RG0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_0LD1LF_1RE1RA_0RA0RD_0LG0RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_19 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0LE_1RF0RA_0LC0RG_0RC0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0RE_1LF0LA_0RC0LG_0LC0LD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_20 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0LF_0RB1RA_0RG1LC_1RE1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0RF_0LB1LA_0LG1RC_1LE1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_21 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0LF_1LA0LA_1RB0RC_1LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0RF_1RA0RA_1LB0LC_1RA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_22 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0RE_0LG1LC_0RB0LF_1LA1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0LE_0RG1RC_0LB0RF_1RA1LB_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1174_23 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0RE_1LG1LC_0RB0LF_1LA1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0LE_1RG1RC_0LB0RF_1RA1LB_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1174_24 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0RE_1LG1LC_0RB0LF_1LA1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0LE_1RG1RC_0LB0RF_1RA1LB_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
