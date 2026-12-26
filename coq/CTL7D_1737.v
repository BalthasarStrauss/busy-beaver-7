(* CTL7D_1737.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1737) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_00 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0LD_---1LE_1RA0RF_0RD0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_0RD0RD_---1RE_1LA0LF_0LD0RG_1RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_01 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RB_---0RE_1LE0LF_1LB0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_0RD0LB_---0LE_1RE0RF_1RB0RG_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_02 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LD_---1LE_1RA0RF_0RD0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0RD_---1RE_1LA0LF_0LD0RG_1RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_03 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LD_1RA1LC_0RG0RF_0RD0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0RD_1LA1RC_0LG0LF_0LD0LC_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_04 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LD_1RA1LC_1RG0RF_0RD0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0RD_1LA1RC_1LG0LF_0LD0LC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_05 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0RD_1LG1RA_0RF0LB_0RG0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0LD_1RG1LA_0LF0RB_0LG0RG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_06 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_1LF1RB_0RC0RD_0LG0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD1LA_1RF1LB_0LC0LD_0RG0RE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_07 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD0LC_0LA1RG_1LF---_1RE0LB_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1LD0RC_0RA1LG_1RF---_1LE0RB_0LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_08 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD1LE_1LA1RG_---0LF_1RG0LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1LD1RE_1RA1LG_---0RF_1LG0RG_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_09 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD1RC_1LE1LG_0RA0LF_1LE0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RB_1LD1LC_1RE1RG_0LA0RF_1RE0RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_10 : ~halts (TM_from_str "1RB1RE_1RC1LC_0LD1LB_1RE1LC_0RA0RF_0RG0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RC_0RD1RB_1LE1RC_0LA0LF_0LG0LB_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_11 : ~halts (TM_from_str "1RB1RE_1RC1LC_1LD0LC_---0LE_1RF0LE_0RA0RG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RC_1RD0RC_---0RE_1LF0RE_0LA0LG_0LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_12 : ~halts (TM_from_str "1RB1RE_1RC1LC_1LD0LD_1RE1LC_1RF0RG_---1RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RC_1RD0RD_1LE1RC_1LF0LG_---1LG_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_13 : ~halts (TM_from_str "1RB1RE_1RC1LC_1LD1RG_1LA1LE_0LD0LF_1LC0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RC_1RD1LG_1RA1RE_0RD0RF_1RC0LB_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_14 : ~halts (TM_from_str "1RB1RE_1RC1LC_1RD1LB_1LC1RE_0LF0RA_---0LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RC_1LD1RB_1RC1LE_0RF0LA_---0RG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_15 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1LC_1RE0LD_1RA0RF_0RG---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB1RC_1LE0RD_1LA0LF_0LG---_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_16 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1LG_1RE1LC_0RA0RF_1RA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB1RG_1LE1RC_0LA0LF_1LA0RD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_17 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1LG_1RE1LC_0RA0RF_1RA0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB1RG_1LE1RC_0LA0LF_1LA0LA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_18 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1LG_1RE1LC_1LE0RF_1RA0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB1RG_1LE1RC_1RE0LF_1LA0LA_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_19 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LD0LG_1LB1LE_1LF0RA_---0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RD0RG_1RB1RE_1RF0LA_---0RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_20 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LD0RA_1LB1LE_1LF0RA_---0LG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RD0LA_1RB1RE_1RF0LA_---0RG_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1737_21 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0LF_---0LE_1RF1LG_0RA0LD_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0RF_---0RE_1LF1RG_0LA0RD_0RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1737_22 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0RA_0LA0LA_1RF0RG_1RC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0LA_0RA0RA_1LF0LG_1LC0RF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1737_23 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0RA_0LA0RB_1RF0RG_1RC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0LA_0RA0LB_1LF0LG_1LC0RF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1737_24 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0RA_1RB0LA_1RF0RG_1RC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0LA_1LB0RA_1LF0LG_1LC0RF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
