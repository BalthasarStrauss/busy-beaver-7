(* CTL7D_150.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 150) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_150_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_0LE1LE_0RF1LD_0RG0LA_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_0RE1RE_0LF1RD_0LG0RA_0LA0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_0LE1LG_0RF1LD_1RA0LC_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_0RE1RG_0LF1RD_1LA0RC_0RD0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_150_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_0RB0LF_1LG1LB_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0RA_0LB0RF_1RG1RB_1RE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE1RG_1LF0LB_1RE1LG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RE1LG_1RF0RB_1LE1RG_0LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LA0LD_1RE0LF_0RC1RB_1LG1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RA0RD_1LE0RF_0LC1LB_1RG1RB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LC_0RE0LF_1RE0RB_---0LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RC_0LE0RF_1LE0LB_---0RG_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_0LE0LF_0RC1LD_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_0RE0RF_0LC1RD_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_0LE0LF_0RB1LD_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB0RD_0RE0RF_0LB1RD_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD0LC_1LE1RF_0RB1LG_0RB0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD0RC_1RE1LF_0LB1RG_0LB0RB_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_09 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE1LD_0LC1LD_1LF0RA_1RE0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RE1RD_0RC1RD_1RF0LA_1LE0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_10 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE1LD_0LC1LD_1RF0RA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RE1RD_0RC1RD_1LF0LA_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_11 : ~halts (TM_from_str "1RB1RA_1LC0RD_---1LD_0RA1LE_1RG0LF_0LG0LA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_---1RD_0LA1RE_1LG0RF_0RG0RA_0LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_12 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LD0LC_0RE0LG_1RF1RA_0RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RD0RC_0LE0RG_1LF1LA_0LA0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_13 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LD1LC_1LE1LC_1LF0RA_1RE0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RD1RC_1RE1RC_1RF0LA_1LE0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_14 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LD1LC_1LE1LC_1RF0RA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RD1RC_1RE1RC_1LF0LA_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_150_15 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LE1LD_0LB0RE_0RA0LB_0LG0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RE1RD_0RB0LE_0LA0RB_0RG0LA_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_16 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LD0LC_1RE0RA_1LF---_0RA0LF_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0RD0RC_1LE0LA_1RF---_0LA0RF_1LD1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_17 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LD0LC_1RE1LF_0RD0LF_0LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RD0RC_1LE1RF_0LD0RF_0RE0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_18 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LD0LC_0LE1RB_0RF0LD_1RG---_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RD0RC_0RE1LB_0LF0RD_1LG---_0LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_19 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RD0LC_0LE1RB_0RF0LD_1RG---_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1LD0RC_0RE1LB_0LF0RD_1LG---_0LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_150_20 : ~halts (TM_from_str "1RB1RA_1LC1RB_1RD0LD_1LE0RB_1RA0LF_0LG0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_1LD0RD_1RE0LB_1LA0RF_0RG0RB_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_21 : ~halts (TM_from_str "1RB1RA_1LC1RD_1RE0LD_1RA0LC_1RF0RF_1RG---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_1LE0RD_1LA0RC_1LF0LF_1LG---_1RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_22 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RE0LD_0LB0LG_1RA1RF_1RC---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LE0RD_0RB0RG_1LA1LF_1LC---_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_150_23 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LE0LD_1RC0LF_0RE1RB_1LG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RE0RD_1LC0RF_0LE1LB_1RG1RC_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_150_24 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
