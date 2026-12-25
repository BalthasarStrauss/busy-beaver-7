(* CTL7D_635.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 635) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_00 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LD1LD_1RE0LC_1RG0LF_---1LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RD1RD_1LE0RC_1LG0RF_---1RC_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_01 : ~halts (TM_from_str "1RB0RE_0LC1RA_0RB1LD_0RE1LG_1LC0LF_0LD---_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0LB1RD_0LE1RG_1RC0RF_0RD---_1RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_02 : ~halts (TM_from_str "1RB0RE_0LC1RA_0RB1LD_1LC1LF_1LC0LG_1LA1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0LB1RD_1RC1RF_1RC0RG_1RA1RE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_03 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LE0RD_0RC---_0LF0LG_1LA0LE_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1RE0LD_0LC---_0RF0RG_1RA0RE_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_04 : ~halts (TM_from_str "1RB0RE_0LC1RB_1LD1LC_1RA0LB_1RG1RF_1LB0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LB_1RD1RC_1LA0RB_1LG1LF_1RB0LD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_05 : ~halts (TM_from_str "1RB0RE_0LC1RD_---0LD_1LA0RF_1RG1LD_0LG1RF_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LD_---0RD_1RA0LF_1LG1RD_0RG1LF_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_06 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LC_1RA0LD_---0RF_1RC1RG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LD_1RD1RC_1LA0RD_---0LF_1LC1LG_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_07 : ~halts (TM_from_str "1RB0RE_0LC1RD_1RD1LD_1LE0LF_1RA1RE_0LG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LD_1LD1RD_1RE0RF_1LA1LE_0RG1RD_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_08 : ~halts (TM_from_str "1RB0RE_0LC1RD_1RF1LA_1LE0RF_---0LB_0RA1RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LD_1LF1RA_1RE0LF_---0RB_0LA1LG_0LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_09 : ~halts (TM_from_str "1RB0RE_0LC1RE_---1LD_1RE0LF_1RA0LB_1LG1LE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_---1RD_1LE0RF_1LA0RB_1RG1RE_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_10 : ~halts (TM_from_str "1RB0RE_0LC1RE_0RE1RD_1RC---_1LF0RF_0LG1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_0LE1LD_1LC---_1RF0LF_0RG1RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_11 : ~halts (TM_from_str "1RB0RE_0LC1RE_1RB0LD_1LE1LB_1RA0LF_1LC0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_1LB0RD_1RE1RB_1LA0RF_1RC0RG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_12 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1LB_1LE0LB_1RF---_0RA0RG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1RD1RB_1RE0RB_1LF---_0LA0LG_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_635_13 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RA1LD_0LE1LC_1LA1LD_1RG0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1LA1RD_0RE1RC_1RA1RD_1LG0RG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_14 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RE0LD_1LC1LA_1RA1RB_1RG---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1LE0RD_1RC1RA_1LA1LB_1LG---_0LC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_15 : ~halts (TM_from_str "1RB0RE_0LC1RG_0RE1LD_0LB1LC_1RF0RC_1RA0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LG_0LE1RD_0RB1RC_1LF0LC_1LA0LD_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_16 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LD1LC_1RA1LF_1RA0RF_1RC0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LG_1RD1RC_1LA1RF_1LA0LF_1LC0RC_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_17 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RD1LC_---1LE_1RF0LE_1RA1LD_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LG_1LD1RC_---1RE_1LF0RE_1LA1RD_0RA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_18 : ~halts (TM_from_str "1RB0RE_0RC---_0LD0LG_1LE0RF_1RF1LF_1RA1RC_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0RD0RG_1RE0LF_1LF1RF_1LA1LC_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_19 : ~halts (TM_from_str "1RB0RE_0RC---_0RD0LE_1RE1RA_1LF0RD_1LG1RG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD0RE_1LE1LA_1RF0LD_1RG1LG_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_20 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0LA_1RA0RG_1LF1RD_1LC1LF_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0RA_1LA0LG_1RF1LD_1RC1RF_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_635_21 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0LE_1RC0LC_1RF1LE_0RG1RA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0RE_1LC0RC_1LF1RE_0LG1LA_0LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_22 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0LF_1RA0LC_1RF0RC_1LC1RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0RF_1LA0RC_1LF0LC_1RC1LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_23 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RF_0LE0RA_1LG0LF_0RD0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LF_0RE0LA_1RG0RF_0LD0LC_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_635_24 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RG_1LE1RG_1RA0LF_1LE1LC_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LG_1RE1LG_1LA0RF_1RE1RC_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
