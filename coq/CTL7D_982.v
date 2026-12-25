(* CTL7D_982.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 982) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_982_00 : ~halts (TM_from_str "1RB1LC_1LC---_1RA0LD_0LE0LA_1RF0LC_0RE0RG_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1LA0RD_0RE0RA_1LF0RC_0LE0LG_0LC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_982_01 : ~halts (TM_from_str "1RB1LC_1LC---_1RA0LD_0LE0LA_1RF0LC_0RE0RG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1LA0RD_0RE0RA_1LF0RC_0LE0LG_0LC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_02 : ~halts (TM_from_str "1RB1LC_1LC---_1RC0LD_0LE0LD_1RE0RF_1LB0RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1LC0RD_0RE0RD_1LE0LF_1RB0LG_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_982_03 : ~halts (TM_from_str "1RB1LC_1LC---_1RD0LC_0LA1RE_0RF0LA_0RD1RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1LD0RC_0RA1LE_0LF0RA_0LD1LG_0LD1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_04 : ~halts (TM_from_str "1RB1LC_1LC---_1RD0LC_1RE1RF_1LF1RA_0RG1RD_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1LD0RC_1LE1LF_1RF1LA_0LG1LD_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_05 : ~halts (TM_from_str "1RB1LC_1LC---_1RF0LD_1LE1LG_1LC1LE_0RA0RG_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1LF0RD_1RE1RG_1RC1RE_0LA0LG_0LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_06 : ~halts (TM_from_str "1RB1LC_1LC---_1RG0LD_1RE0LA_1RF0RD_0RC1RD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1LG0RD_1LE0RA_1LF0LD_0LC1LD_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_07 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD1LB_1RE1RG_1RF1LE_---0RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD1RB_1LE1LG_1LF1RE_---0LG_1RB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_08 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LG0LD_1RE0LB_1RF---_1RB0RE_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_0RG0RD_1LE0RB_1LF---_1LB0LE_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_09 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LG0LD_1RE0LB_1RF---_1RB0RE_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_0RG0RD_1LE0RB_1LF---_1LB0LE_0RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_10 : ~halts (TM_from_str "1RB1LC_1LC0LA_1LG1LD_1RE0LF_1RB0RD_1RG0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_1RG1RD_1LE0RF_1LB0LD_1LG0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_11 : ~halts (TM_from_str "1RB1LC_1LC0LB_1LD1LA_1LE1LG_0RF0RA_1LG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_1RD1RA_1RE1RG_0LF0LA_1RG1LF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_12 : ~halts (TM_from_str "1RB1LC_1LC0LB_1LG1RD_0RE0LD_0RF---_1RC0RC_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_1RG1LD_0LE0RD_0LF---_1LC0LC_1LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_13 : ~halts (TM_from_str "1RB1LC_1LC0LB_1LG1RD_0RE0LD_0RF---_1RC0RC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_1RG1LD_0LE0RD_0LF---_1LC0LC_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_14 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_1RA0RE_---0RF_0LG0RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_1LA0LE_---0LF_0RG0LG_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_15 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RE1LD_0LB0LG_1RG0RF_1RC0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LE1RD_0RB0RG_1LG0LF_1LC0LC_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_16 : ~halts (TM_from_str "1RB1LC_1LC0LE_---0LD_1RA1LE_0LF0RD_0LA1LG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RE_---0RD_1LA1RE_0RF0LD_0RA1RG_1RE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_17 : ~halts (TM_from_str "1RB1LC_1LC0LE_1LA0LD_1LC0RF_---1RA_1RG0RE_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RE_1RA0RD_1RC0LF_---1LA_1LG0LE_0LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_18 : ~halts (TM_from_str "1RB1LC_1LC0LE_1RD0LB_1RE0RC_1LF0RC_---0LG_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RE_1LD0RB_1LE0LC_1RF0LC_---0RG_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_19 : ~halts (TM_from_str "1RB1LC_1LC0LE_1RE1LD_1LA0LG_---1RF_0RA0LA_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RE_1LE1RD_1RA0RG_---1LF_0LA0RA_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_20 : ~halts (TM_from_str "1RB1LC_1LC0LF_0RG1RD_0RC1RE_1LB1RC_0LA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_0LG1LD_0LC1LE_1RB1LC_0RA1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_21 : ~halts (TM_from_str "1RB1LC_1LC0LG_0LE1LD_1LB0LA_0RF0LE_1LA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_0RE1RD_1RB0RA_0LF0RE_1RA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_22 : ~halts (TM_from_str "1RB1LC_1LC0LG_0RF0LD_1LE0LA_0LB0RB_0RA1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_0LF0RD_1RE0RA_0RB0LB_0LA1LC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_23 : ~halts (TM_from_str "1RB1LC_1LC0LG_1LA0RD_---1RE_0RF1RA_1RG1LB_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_1RA0LD_---1LE_0LF1LA_1LG1RB_0LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_982_24 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LF1LD_1LE0LG_1RB0LD_---1RA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0RF1RD_1RE0RG_1LB0RD_---1LA_0RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
