(* CTL7D_4185.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4185) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LF1LD_0RE0LC_0RG0LB_1RB0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RF1RD_0LE0RC_0LG0RB_1LB0LA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_01 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RE0LD_0LE0RA_1LF1LD_1RD1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LE0RD_0RE0LA_1RF1RD_1LD1RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_02 : ~halts (TM_from_str "1RB1RD_1RC---_1LA0LE_0RE1LC_1LF0LD_1RG1LF_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RA0RE_0LE1RC_1RF0RD_1LG1RF_1RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_03 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LC1RA_1LB1RE_0LG0RF_1RG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RC1LA_1RB1LE_0RG0LF_1LG---_1RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_04 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RB_0RE0RA_1LF---_1LB0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LB_0LE0LA_1RF---_1RB0RG_1RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_05 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RB_1RE0RA_1LF0RG_1LB0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LB_1LE0LA_1RF0LG_1RB0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_06 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RG_1LD1LE_1LC1LA_---0RA_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LG_1RD1RE_1RC1RA_---0LA_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_07 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1RC_0LF0LE_1LA0LC_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD1LC_0RF0RE_1RA0RC_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_08 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD0RG_0LA1RA_1LF---_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0RC_1LD0LG_0RA1LA_1RF---_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_09 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD---_1RA1RA_1LF0RD_1RA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD---_1LA1LA_1RF0LD_1LA0RG_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_10 : ~halts (TM_from_str "1RB1RE_0LC1LC_1LD1LB_0RA0LG_0RF1RA_0RA0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_1RD1RB_0LA0RG_0LF1LA_0LA0RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_11 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LC0LD_1RA1LD_0RF0RG_0RC0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RC_1RC0RD_1LA1RD_0LF0LG_0LC0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_12 : ~halts (TM_from_str "1RB1RE_0RC1LF_0RD0LA_1RE0RE_1LB0LF_1LG1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RF_0LD0RA_1LE0LE_1RB0RF_1RG1RC_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4185_13 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE0LG_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_14 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0RG_1LE1RD_1RA0LF_0LE0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0LG_1RE1LD_1LA0RF_0RE0RB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4185_15 : ~halts (TM_from_str "1RB1RE_1LC---_1RC1LD_1LE0LG_0RF0LC_0RA0RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LC1RD_1RE0RG_0LF0RC_0LA0LG_1LF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_16 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF0RG_1LE1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF0LG_1RE1LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_17 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RD0RB_0RE1LF_1LB1RE_1LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LD0LB_0LE1RF_1RB1LE_1RG0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_18 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RE0LD_1LA0LG_1LD1RF_0RA---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_0LE0RD_1RA0RG_1RD1LF_0LA---_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_19 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RB0LD_1LB---_1LF0LG_1RB0LE_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LB0RD_1RB---_1RF0RG_1LB0RE_0RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_20 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC1LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC1RG_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_21 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RB1LD_1RE0LC_---0RF_1RC0LG_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LB1RD_1LE0RC_---0LF_1LC0RG_0RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_22 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RD0LB_1LB1RA_1RF0RD_---0RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1LD0RB_1RB1LA_1LF0LD_---0LG_0LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_23 : ~halts (TM_from_str "1RB1RE_1LC1LB_---1LD_1LE1LG_0RA1RF_1LB0LA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_---1RD_1RE1RG_0LA1LF_1RB0RA_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4185_24 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RG1RE_0LE1RF_0RA1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LG1LE_0RE1LF_0LA1LD_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
