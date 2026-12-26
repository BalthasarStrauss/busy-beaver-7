(* CTL7D_1928.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1928) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RA_1LG0LE_0RB1LA_1LA---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RF1LA_1RG0RE_0LB1RA_1RA---_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA0RA_0LE1LC_1LF0RB_1RG---_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RA0LA_0RE1RC_1RF0LB_1LG---_1LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_02 : ~halts (TM_from_str "1RB0LD_1LC0RG_---1RA_1RF1LE_0LD1LD_0RA1LB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_---1LA_1LF1RE_0RD1RD_0LA1RB_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_03 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE1LD_0LB1LG_0RF1RE_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE1RD_0RB1RG_0LF1LE_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_04 : ~halts (TM_from_str "1RB0LD_1LC1LG_1LD0LC_0RE1LB_---1RF_1RA0RE_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RG_1RD0RC_0LE1RB_---1LF_1LA0LE_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_05 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RD_0LE1RF_1LG0LA_1LE0RC_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LD_0RE1LF_1RG0RA_1RE0LC_0RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_06 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RB_1LE0RD_1LF1LE_1LG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LB_1RE0LD_1RF1RE_1RG1RB_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_07 : ~halts (TM_from_str "1RB0LD_1RC0LE_0RD0RE_1LB0LA_1RF1RG_1LA0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_0LD0LE_1RB0RA_1LF1LG_1RA0LD_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_08 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LD---_1LE1LD_1LA1RE_0RA1RG_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0RD---_1RE1RD_1RA1LE_0LA1LG_1RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_1LA0LE_1LF---_0RA0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_1RA0RE_1RF---_0LA0RG_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1928_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_1RB1LE_1RF1RG_---1LA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_1LB1RE_1LF1LG_---1RA_0LF1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RB_1LA0LE_0LD0LF_0LG---_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LB_1RA0RE_0RD0RF_0RG---_0LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_0RF1LA_1RG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_0LF1RA_1LG0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_1RA1RG_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF---_1LA1LG_0LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RG_0RC1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LG_0LC1LF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_15 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_1RF0RG_1RA0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_1LF0LG_1LA0RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1928_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RG_0LF0LE_1LA1LD_1LB0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LG_0RF0RE_1RA1RD_1RB0RA_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_17 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LF_1LA0LE_1LF1LD_---1RG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0RF_1RA0RE_1RF1RD_---1LG_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1928_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RC_1LA0LE_1LC1LF_0LC1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LC_1RA0RE_1RC1RF_0RC1RG_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_19 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LD_1LA0LE_1RF0RE_0LC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RD_1RA0RE_1LF0LE_0RC0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_20 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LF_1LA0LE_0LG1LD_0LG0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RF_1RA0RE_0RG1RD_0RG0LC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_21 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0LF_1LE1RF_0LA0LE_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0LD0RF_1RE1LF_0RA0RE_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1928_22 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RA_1LA0LE_1LF1RE_0LG0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1LA_1RA0RE_1RF1LE_0RG0RA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1928_23 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_0LC0LB_0RA---_0RG0LB_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_0RC0RB_0LA---_0LG0RB_0RD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1928_24 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LD_0RE0LB_0LF0LC_0LC0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1RD_0LE0RB_0RF0RC_0RC0LA_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
