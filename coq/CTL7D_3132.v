(* CTL7D_3132.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3132) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_00 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LB1LD_1RE1LF_0LA0RF_0LA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RB1RD_1LE1RF_0RA0LF_0RA0LB_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3132_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LB0LD_1LE0LA_0RF1RC_1RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RB0RD_1RE0RA_0LF1LC_1LD1LG_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_02 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0LD_1RE0LD_1RE0RF_1LB1RF_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0RD_1LE0RD_1LE0LF_1RB1LF_0LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3132_03 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LD0LC_1RE1RB_0RA1RF_0RE1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RD0RC_1LE1LB_0LA1LF_0LE1LA_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_04 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RD0LC_1RE---_1LA0RF_1RA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LD0RC_1LE---_1RA0LF_1LA1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_05 : ~halts (TM_from_str "1RB1LG_1LC1RG_0LC1RD_0LE0RC_---1RF_1LA1RB_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_0RC1LD_0RE0LC_---1LF_1RA1LB_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_06 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0LA_0RE1RE_1LF1RD_1LA0RC_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0RA_0LE1LE_1RF1LD_1RA0LC_0RD0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_07 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1RE_0LA1LC_0RC0LF_---0RB_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD1LE_0RA1RC_0LC0RF_---0LB_0RB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3132_08 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0LC_1RE0LC_0RA0RF_0LG---_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0RC_1LE0RC_0LA0LF_0RG---_1LG0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_09 : ~halts (TM_from_str "1RB1LG_1RC1LA_0LD1LA_1RE1LD_0RF1RE_1LC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_0RD1RA_1LE1RD_0LF1LE_1RC1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_10 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1RF0RC_0RC1RD_---1LB_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1LF0LC_0LC1LD_---1RB_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_11 : ~halts (TM_from_str "1RB1LG_1RC1RE_0RD0LA_1LA1RC_1RF0RC_0LG---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_0LD0RA_1RA1LC_1LF0LC_0RG---_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_12 : ~halts (TM_from_str "1RB1RA_0LC1RA_---1LD_1RA1LE_1RG0LF_1LE1LG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LA_---1RD_1LA1RE_1LG0RF_1RE1RG_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_13 : ~halts (TM_from_str "1RB1RA_0LC1RF_0RD0LD_1LE0LB_1RA0LG_1LD0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_0LD0RD_1RE0RB_1LA0RG_1RD0LC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_14 : ~halts (TM_from_str "1RB1RA_0RC1RG_0LD0LG_1RE0RA_1RF---_1LG1RD_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_0RD0RG_1LE0LA_1LF---_1RG1LD_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_15 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0LD1RE_0RA0RF_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0RD1LE_0LA0LF_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_16 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1LF0RC_1RB0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0RA_1RF0LC_1LB0RG_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_17 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LF_1RC0LG_1RA1LD_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE1RF_1LC0RG_1LA1RD_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_18 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LD1LB_1LE1LF_1RA1LE_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0RD1RB_1RE1RF_1LA1RE_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_19 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LD1LB_1RA0LE_1LC0LF_---1LG_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RD1RB_1LA0RE_1RC0RF_---1RG_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF0LD_1RA0LC_0RF0RG_1LD0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LF0RD_1LA0RC_0LF0LG_1RD0RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_21 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RB1LD_1RA1LE_---0LC_0RC0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LB1RD_1LA1RE_---0RC_0LC0RG_1RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_22 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RB1LD_1RA1LE_---0LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LB1RD_1LA1RE_---0RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_23 : ~halts (TM_from_str "1RB1RA_1LC1RA_0LG0LD_0RE1LG_1RF---_0RE1RA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0RG0RD_0LE1RG_1LF---_0LE1LA_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3132_24 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LD0LC_0LE---_0RA1LF_1LG0LG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RD0RC_0RE---_0LA1RF_1RG0RG_1RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
