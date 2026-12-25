(* CTL7D_069.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 69) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RA_1LE1LE_1LA0LD_0LF0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LA_1RE1RE_1RA0RD_0RF0LG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1RA_1LE1LE_1LA0LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD1LA_1RE1RE_1RA0RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LA_1RE0RA_1LC0RF_1LG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RA_1LE0LA_1RC0LF_1RG1LD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LA_1LE---_1LE0LF_1RG1LF_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RA_1RE---_1RE0RF_1LG1RF_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RA_1LE1LE_1LA0LD_0LF0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LA_1RE1RE_1RA0RD_0RF0LG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD0RD_1LA1LE_1LD1RF_---0RB_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD0LD_1RA1RE_1RD1LF_---0LB_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_06 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD---_1RE0RA_1LF0RG_1LD1LA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD---_1LE0LA_1RF0LG_1RD1RA_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD---_1RE0RA_1LF0RG_1LD1LA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD---_1LE0LA_1RF0LG_1RD1RA_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RE_1LF0LA_1LC0LG_0LB---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LE_1RF0RA_1RC0RG_0RB---_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1LF_1LA0RA_1RC0LC_0LA1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1RF_1RA0LA_1LC0RC_0RA1RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_10 : ~halts (TM_from_str "1RB0LF_0LC0LG_0LE1LD_0RE0LB_1RF1RA_1LA1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RG_0RE1RD_0LE0RB_1LF1LA_1RA1LD_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_11 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_0LE1LG_1RA0LA_0RE1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_0RE1RG_1LA0RA_0LE1RC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RG1LA_1RE---_1RF0RD_1RC0LA_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_0LG1RA_1LE---_1LF0LD_1LC0RA_1RF1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_13 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RE0LD_0RC0LC_1RF---_1LA1LG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_0LE0RD_0LC0RC_1LF---_1RA1RG_0LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_14 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_1RE0RG_1RA0RF_1RD0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RA_1LE0LG_1LA0LF_1LD0RF_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_15 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_1RE1RG_1RA0RF_1RD0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RA_1LE1LG_1LA0LF_1LD0RF_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_16 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_1RE1RG_1RA0RF_1RD0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LD1RA_1LE1LG_1LA0LF_1LD0RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_17 : ~halts (TM_from_str "1RB0LF_0LC1RD_0RA1LB_0RB1RE_1LF1RA_1RC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_0LA1RB_0LB1LE_1RF1LA_1LC0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_18 : ~halts (TM_from_str "1RB0LF_0LC1RG_0RA0RD_1RE0RA_1LA1RB_1LA0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_0LA0LD_1LE0LA_1RA1LB_1RA0RB_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_19 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LA0LD_1RE0RD_1RC---_0RB0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RA0RD_1LE0LD_1LC---_0LB0RC_0LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_20 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LA_1RE1RA_1RF1RA_1LG0LF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD0RA_1LE1LA_1LF1LA_1RG0RF_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_21 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LF_1RE1RA_1RF1RA_1LG0LF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD0RF_1LE1LA_1LF1LA_1RG0RF_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_22 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LD_1RE1RA_1RF1RA_1LG0LF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1RD_1LE1LA_1LF1LA_1RG0RF_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_23 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LG_1LE1LB_1RA0RG_1LG1LF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1RG_1RE1RB_1LA0LG_1RG1RF_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_069_24 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LG_1LE1RD_1RA0RG_1LG1LF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1RG_1RE1LD_1LA0LG_1RG1RF_1LE0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
