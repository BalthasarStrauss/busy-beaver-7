(* CTL7D_1941.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1941) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_00 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_0LE1LD_1RF0LE_1RA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_0RE1RD_1LF0RE_1LA0LG_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1941_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1LC0LD_1RB0RF_0RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA0RD_1RC0RD_1LB0LF_0LA0LG_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RD0LB_1RA0RC_1LF1RG_0LA1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LD0RB_1LA0LC_1RF1LG_0RA1RE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_03 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LE0LD_1RC1LC_1RA0RF_0LC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RE0RD_1LC1RC_1LA0LF_0RC1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_04 : ~halts (TM_from_str "1RB0RE_1LC0RE_0RD0LD_1RA0LF_0LC1RG_1LD0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0LD0RD_1LA0RF_0RC1LG_1RD0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_1RA0LG_0LB1RF_1RA0LC_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---1RD_1LA0RG_0RB1LF_1LA0RC_1LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1LE0RF_1RA1RE_1RG---_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD0RC_1RE0LF_1LA1LE_1LG---_0RE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LA0LD_1LE1RC_1RB0LB_0RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RA0RD_1RE1LC_1LB0RB_0LE0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_08 : ~halts (TM_from_str "1RB0RE_1LC1LB_---0LD_1LE0LF_1RA1LE_0LG1LC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_---0RD_1RE0RF_1LA1RE_0RG1RC_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1941_09 : ~halts (TM_from_str "1RB0RE_1LC1LC_1RA0LD_0LB1LB_1RF0RA_1RG---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RC_1LA0RD_0RB1RB_1LF0LA_1LG---_0LC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_10 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RA0LD_0LB0LF_1RA1RA_1LD1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1LA0RD_0RB0RF_1LA1LA_1RD1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_11 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD0LC_0RE0LB_1RA1RE_0LD1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD0RC_0LE0RB_1LA1LE_0RD1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC0LC_0RF0LG_1RB---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC0RC_0LF0RG_1LB---_0LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_13 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LF_1RA0RG_0LC0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RF_1LA0LG_0RC0RD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1941_14 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LE1RD_1LE0RB_1RF0LC_0RG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RE1LD_1RE0LB_1LF0RC_0LG---_0LB1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_1LF0RF_1LG0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_1RF0LF_1RG0LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_16 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RF0LD_1LE1LC_0LF1LE_1RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LF0RD_1RE1RC_0RF1RE_1LG0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_17 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LB_1LE1RD_1RF0LE_0RA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD1RB_1RE1LD_1LF0RE_0LA1RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1941_18 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD0LB_0RF0LA_1RE0RC_1LG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LD0RB_0LF0RA_1LE0LC_1RG1LA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_19 : ~halts (TM_from_str "1RB0RE_1RC0LB_1RD0LG_1LE---_0LF1LE_1RG0LC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1LD0RG_1RE---_0RF1RE_1LG0RC_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_20 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RG_1LA1LE_1RF1LD_---0RA_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD0LG_1RA1RE_1LF1RD_---0LA_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_21 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_1RE1LE_1LD0LF_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_1LE1RE_1RD0RF_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_22 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RF_1LE0LD_0LF0RG_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD1LF_1RE0RD_0RF0LG_1LA0RF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_23 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LD1RA_0RF0LB_0RG0LF_1LC---_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_0RD1LA_0LF0RB_0LG0RF_1RC---_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1941_24 : ~halts (TM_from_str "1RB0RE_1RC1LB_1LD1RF_1RE1LA_---0LC_1RG0LD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1RD1LF_1LE1RA_---0RC_1LG0RD_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
