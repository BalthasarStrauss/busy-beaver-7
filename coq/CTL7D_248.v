(* CTL7D_248.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 248) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_00 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0RB_0LG0LE_0LE1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0LB_0RG0RE_0RE1RF_0RA0RG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_01 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0RB_1LG0LE_0LE1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0LB_1RG0RE_0RE1RF_0RA0RG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_02 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD0RG_0LE1LD_1RE1LB_0RA1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD0LG_0RE1RD_1LE1RB_0LA1LF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_248_03 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD0LG_0RF0LE_0LG0LD_1RA---_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD0RG_0LF0RE_0RG0RD_1LA---_0RA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_04 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0LD_1RE0LA_1LA---_1LE1RG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1LD0RD_1LE0RA_1RA---_1RE1LG_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_05 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0LD_1RE0LA_1LA---_1LG1RF_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1LD0RD_1LE0RA_1RA---_1RG1LF_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_06 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0LD_1RE0LA_1LA0RG_1LE1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1LD0RD_1LE0RA_1RA0LG_1RE1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_07 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0LD_1RE0LA_1LA1RG_1LE1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1LD0RD_1LE0RA_1RA1LG_1RE1LF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_08 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0LG_1RE0LA_1LA0RG_1LE1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1LD0RG_1LE0RA_1RA0LG_1RE1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_09 : ~halts (TM_from_str "1RB0LB_1RC0RG_0LD---_0LE1LD_1RE1LF_0RA0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_0RD---_0RE1RD_1LE1RF_0LA0LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_10 : ~halts (TM_from_str "1RB0LB_1RC1LA_0RD1LG_0RE0LB_1LF0RC_1LB---_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_0LD1RG_0LE0RB_1RF0LC_1RB---_0RF1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_11 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_1RG1LB_0LB0RF_1LE0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_1LG1RB_0RB0LF_1RE0LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_12 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD0RE_1LE1RF_1LE0LA_---1RG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD0LE_1RE1LF_1RE0RA_---1LG_1LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_13 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD0RE_1LE1RF_1LE0LA_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD0LE_1RE1LF_1RE0RA_---1LG_1LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_14 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD0RE_1LE1RF_1LE0LA_---1RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD0LE_1RE1LF_1RE0RA_---1LG_1LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_15 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RE_1LE1RG_0LF1RC_0RG0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LE_1RE1LG_0RF1LC_0LG0RA_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_248_16 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RF_0LD0RE_1LF---_1LG0RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LF_0RD0LE_1RF---_1RG0LG_1LF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_248_17 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RF_0RE0LG_1LB---_0LD0RB_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LF_0LE0RG_1RB---_0RD0LB_1RF1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_248_18 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RF_1RE0LG_1LF---_0LD0RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LF_1LE0RG_1RF---_0RD0LB_0RG1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_248_19 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RF_1RE0LG_1LF---_0LD0RB_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LF_1LE0RG_1RF---_0RD0LB_1RF1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_248_20 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RF_1RE0LG_1LF---_0LD0RB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LF_1LE0RG_1RF---_0RD0LB_1LF1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_248_21 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RF_1RE0LG_1RF---_0LD0RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LF_1LE0RG_1LF---_0RD0LB_0RG1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_248_22 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RF_1RE0LG_1RF---_0LD0RB_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LF_1LE0RG_1LF---_0RD0LB_1RF1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_248_23 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RF_1RE0LG_1RF---_0LD0RB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LF_1LE0RG_1LF---_0RD0LB_1LF1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_248_24 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0LE_1RE0LA_1LA1RF_0RD1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0RE_1LE0RA_1RA1LF_0LD1LG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
