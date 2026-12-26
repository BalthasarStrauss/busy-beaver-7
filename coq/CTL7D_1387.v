(* CTL7D_1387.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1387) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_00 : ~halts (TM_from_str "1RB0LD_1RC1LC_1RD0RA_1LE0RF_1RC1LF_0RG1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1LD0LA_1RE0LF_1LC1RF_0LG1RD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_01 : ~halts (TM_from_str "1RB0LD_1RC1LC_1RD0RA_1LE0RG_1RC1LF_0RC1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1LD0LA_1RE0LG_1LC1RF_0LC1RD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_02 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LA1RG_1RF1RE_0LB0RA_1LF0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RD_1RA1LG_1LF1LE_0RB0LA_1RF0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_03 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LD0RE_---1LE_0RG1LF_0RB0LB_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RD0LE_---1RE_0LG1RF_0LB0RB_0RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_04 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RA_1LE0RG_1RC1LF_0RC1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1LD0LA_1RE0LG_1LC1RF_0LC1RD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_05 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RA_1LE1RG_1RC1LF_0RC1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1LD0LA_1RE1LG_1LC1RF_0LC1RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_06 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1RA0LA_1RF1RG_0LE0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1LA0RA_1LF1LG_0RE0RB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RA_1LA0LE_1LD1LD_0LF0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LA_1RA0RE_1RD1RD_0RF0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_08 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD0LE_1LC1LD_0LF0LE_1RF0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_0LD0RE_1RC1RD_0RF0RE_1LF0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_09 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_1RA0LA_0RF1RA_0LD0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LE_1LA0RA_0LF1LA_0RD0LC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_10 : ~halts (TM_from_str "1RB0LE_0LC0LA_1RD0RC_0RE1RG_1LF1RF_0LA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RA_1LD0LC_0LE1LG_1RF1LF_0RA0LE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_---0RD_1LE1RG_1LA1LG_1RB1LG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_---0LD_1RE1LG_1RA1RG_1LB1RG_1LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1387_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LG0LD_1RA1LD_---1RF_1LC0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_0RG0RD_1LA1RD_---1LF_1RC0LG_1LE1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_13 : ~halts (TM_from_str "1RB0LE_0LC0RG_0RA1LD_1LE1LA_0LF0RC_0RB0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_0LA1RD_1RE1RA_0RF0LC_0LB0RC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_14 : ~halts (TM_from_str "1RB0LE_0LC1RA_0LF1RD_1RE---_1RC0RG_0LG1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LA_0RF1LD_1LE---_1LC0LG_0RG1RF_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_15 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA1RD_0RC0RA_0LG0LF_1RB0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA1LD_0LC0LA_0RG0RF_1LB0RC_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_16 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RG1LD_1LE1LF_0LF0RC_0RA1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1LG1RD_1RE1RF_0RF0LC_0LA1RC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_17 : ~halts (TM_from_str "1RB0LE_0LC1RD_---1LA_1RE1RA_1LF0RA_0LG1LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_---1RA_1LE1LA_1RF0LA_0RG1RE_0LA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_18 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LF1RA_0LG1LA_0LA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1RA1RC_1RF1LA_0RG1RA_0RA0LF_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_19 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RA0LD_0LE1LD_1RC1LE_1RG1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_0LA0RD_0RE1RD_1LC1RE_1LG1LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_20 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RD1RC_1LE---_1LA0LA_1LF0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_0LD1LC_1RE---_1RA0RA_1RF0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_21 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0LA_1LE1RA_1LF0LC_0LG0RE_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD0RA_1RE1LA_1RF0RC_0RG0LE_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_22 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA1LE_1LF1LC_1RG0LA_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LF_0RA1RE_1RF1RC_1LG0RA_0LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_23 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LC1RD_0RE1LE_1RF0LA_1LD1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1RC1LD_0LE1RE_1LF0RA_1RD1LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1387_24 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD1LE_0LE0RF_1LC1LD_1RG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD1RE_0RE0LF_1RC1RD_1LG0RB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
