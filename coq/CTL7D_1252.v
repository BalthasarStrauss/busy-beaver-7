(* CTL7D_1252.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1252) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_00 : ~halts (TM_from_str "1RB1LG_0LC0LB_1RE1LD_1RC1LA_1RD1RF_1RB0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RB_1LE1RD_1LC1RA_1LD1LF_1LB0LG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_01 : ~halts (TM_from_str "1RB1LG_0LC0LD_---1LD_1RE0LE_1RF1LB_1LA0LG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_---1RD_1LE0RE_1LF1RB_1RA0RG_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_02 : ~halts (TM_from_str "1RB1LG_0LC0LD_1LD1LB_1RE1RE_1RA0RF_0RG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_1RD1RB_1LE1LE_1LA0LF_0LG1LD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_03 : ~halts (TM_from_str "1RB1LG_0LC0LD_1RE1LA_---1LB_1RF1LB_1LC0RG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_1LE1RA_---1RB_1LF1RB_1RC0LG_0LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_04 : ~halts (TM_from_str "1RB1LG_0LC0LE_---1LD_1LA1LG_1RF1LE_0LC0RE_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RE_---1RD_1RA1RG_1LF1RE_0RC0LE_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_05 : ~halts (TM_from_str "1RB1LG_0LC0LF_1RC0RD_1LE1RD_1LA1LA_---0LB_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RF_1LC0LD_1RE1LD_1RA1RA_---0RB_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_06 : ~halts (TM_from_str "1RB1LG_0LC0LG_1LE1RD_1RE---_1RF0LG_1RC0RE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RG_1RE1LD_1LE---_1LF0RG_1LC0LE_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_07 : ~halts (TM_from_str "1RB1LG_0LC0RC_0RD1LA_0LE0RF_1LF---_1LA0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_0LD1RA_0RE0LF_1RF---_1RA0RG_1RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_08 : ~halts (TM_from_str "1RB1LG_0LC0RC_1LD1RC_0RF0LE_1LB0LA_0RA1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_1RD1LC_0LF0RE_1RB0RA_0LA1LD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_09 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RE0LD_1LC1LD_0RF0RA_1LG1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_1LE0RD_1RC1RD_0LF0LA_1RG1LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_10 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RE0LD_1LC1LF_0RF0RA_1LC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_1LE0RD_1RC1RF_0LF0LA_1RC1LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_11 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LA1LA_0RE---_1RF0RF_0LG0RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_0RA1RA_0LE---_1LF0LF_0RG0LA_0RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_12 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LD1LC_0RE1LA_0LF0LC_1RA---_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_0RD1RC_0LE1RA_0RF0RC_1LA---_0RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_13 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_0RE1LF_1LF0RB_0LC1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA0RC_0LE1RF_1RF0LB_0RC1RE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_14 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LG1LD_1RB0LD_1RF0LD_1RA0RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_0RG1RD_1LB0RD_1LF0RD_1LA0LF_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_15 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RA0RD_1LE---_0LF0RB_1LG0LB_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_0LA0LD_1RE---_0RF0LB_1RG0RB_1LG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_16 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_1LB1RB_0RF0LE_1LD1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA0RD_1RB1LB_0LF0RE_1RD1LF_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_17 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_1LB1RB_0RF1LD_1LD1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA0RD_1RB1LB_0LF1RD_1RD1LF_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_18 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LG1LD_0RB---_1LF0RA_0LC0LC_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_1RG1RD_0LB---_1RF0LA_0RC0RC_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_19 : ~halts (TM_from_str "1RB1LG_0LC0RF_---1LD_0LE0LA_0RF0LE_1LA1RF_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_---1RD_0RE0RA_0LF0RE_1RA1LF_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1252_20 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LD0LB_1RE1LA_1LD0RD_1RD0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_0RD0RB_1LE1RA_1RD0LD_1LD0RA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_21 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA1LD_0LE---_1LB0RE_0RG1RB_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA1RD_0RE---_1RB0LE_0LG1LB_0RE0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_22 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD1LB_0LE0RA_0RA0LB_0RD0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD1RB_0RE0LA_0LA0RB_0LD0LE_1RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_23 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LG0LD_0RE---_0RF0LE_1LB0RA_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RG0RD_0LE---_0LF0RE_1RB0LA_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1252_24 : ~halts (TM_from_str "1RB1LG_0LC1LA_---1LD_1LE1LF_1RF0LD_0LB0RE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RA_---1RD_1RE1RF_1LF0RD_0RB0LE_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
