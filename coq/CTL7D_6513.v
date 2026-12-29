(* CTL7D_6513.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6513) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_00 : ~halts (TM_from_str "1RB---_0LC0LC_1LF0LD_0RE1LB_1RF1RE_1LD0RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1RF0RD_0LE1RB_1LF1LE_1RD0LG_0LA0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0LE1LC_0RF1LG_1LB0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LE1RD_0RE1RC_0LF1RG_1RB0RG_1LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_02 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_1RD0LE_1LF1RE_1RG0LD_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LG_1LD0RE_1RF1LE_1LG0RD_0LB1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_03 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LC_0RE0RG_0RG0LF_1LE0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RC_0LE0LG_0LG0RF_1RE0RF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_04 : ~halts (TM_from_str "1RB---_0RC1LB_0RD0RG_1LD1RE_1RA0LF_1RE0LE_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_0LD0LG_1RD1LE_1LA0RF_1LE0RE_0RF1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6513_05 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RE_1RE0LE_1LF0LA_1LG1LF_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD0LE_1LE0RE_1RF0RA_1RG1RF_0LB0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_06 : ~halts (TM_from_str "1RB---_1LC0LE_1RE1RD_1LB0LC_0LF0RG_0RD0LD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LE1LD_1RB0RC_0RF0LG_0LD0RD_0LC0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6513_07 : ~halts (TM_from_str "1RB---_1LC1RE_0RG0LD_1RA0LC_1RF1RC_1RD0RC_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LG0RD_1LA0RC_1LF1LC_1LD0LC_1RE1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_08 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1LE1LD_1LB0RB_1RG1LB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LF_1RE1RD_1RB0LB_1LG1RB_0LA1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_09 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_0RF0LC_1LD1LG_0LB1RA_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RE_0LF0RC_1RD1RG_0RB1LA_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RC0RE_1RA0LD_1LG0LD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LC0LE_1LA0RD_1RG0RD_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_11 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RF0LE_0LF0RE_1LC0RA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LF0RE_0RF0LE_1RC0LA_1RB0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_12 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0LE_1LE0RA_0LF1LC_1LG0LE_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0RE_1RE0LA_0RF1RC_1RG0RE_1LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_13 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0RA1LE_0LD0LC_1LE0RA_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0LA1RE_0RD0RC_1RE0LA_0LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_14 : ~halts (TM_from_str "1RB0LA_0RC0LA_1LC0LD_1RE0LF_0RF---_1RA1RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RA_1RC0RD_1LE0RF_0LF---_1LA1LG_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6513_15 : ~halts (TM_from_str "1RB0LB_0LC0LE_---0RD_1RE0LG_1RF1RA_0LD0RB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RE_---0LD_1LE0RG_1LF1LA_0RD0LB_1RD1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6513_16 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RD1LC_1RB1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0LD1RC_1LB1RB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_17 : ~halts (TM_from_str "1RB0LB_0RC---_1RD0LG_1LE1RE_0LG0LF_0LD0RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_1LD0RG_1RE1LE_0RG0RF_0RD0LA_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_18 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RA_1RE0LF_1LF---_0RB1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LA_1LE0RF_1RF---_0LB1RG_0RF1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_19 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA0RD_1RE0RA_1RF---_1RG0RA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RA0LD_1LE0LA_1LF---_1LG0LA_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6513_20 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RE_1LE0LF_0RC0RA_0LG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LE_1RE0RF_0LC0LA_0RG---_1LA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_21 : ~halts (TM_from_str "1RB0LC_1LC0LF_1RD1LB_0RE1LE_1RA0RA_0LG1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1LD1RB_0LE1RE_1LA0LA_0RG1RB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6513_22 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_1LB1RE_0RA1RF_0RG1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA1RD_1RB1LE_0LA1LF_0LG1RA_---1LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6513_23 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LC_0RF0RE_0RC0LD_1RB0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RC_0LF0LE_0LC0RD_1LB0LG_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6513_24 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LG_1LE0LA_1LA1RE_---0RD_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RG_1RE0RA_1RA1LE_---0LD_0LE1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
