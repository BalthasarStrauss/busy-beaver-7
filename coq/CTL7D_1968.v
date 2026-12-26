(* CTL7D_1968.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1968) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_00 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD0RB_1LE0LC_1RF0LD_1RA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1RD0LB_1RE0RC_1LF0RD_1LA0LE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_01 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD0RB_1LE0LC_1RF0LD_1RA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1RD0LB_1RE0RC_1LF0RD_1LA0LE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_02 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1LD_1LE0LC_1RF0LD_1RA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1RD1RD_1RE0RC_1LF0RD_1LA0LE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_03 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RB1LD_1LE0LC_1RF0LD_1RA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1LB1RD_1RE0RC_1LF0RD_1LA0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_04 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RC1LD_1LE0LC_1RF0LD_1RA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1LC1RD_1RE0RC_1LF0RD_1LA0LE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_05 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RD1LC_1RB0LE_1LC1LD_0RA---_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1LD1RC_1LB0RE_1RC1RD_0LA---_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_06 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RE0LD_1LB0LA_1LB0RB_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1LE0RD_1RB0RA_1RB0LB_---0LG_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1968_07 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RE1RD_0RB0LD_1LF0RC_0RA1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1LE1LD_0LB0RD_1RF0LC_0LA1RC_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_08 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LA_1RE1LF_1RC0LE_1LE0RA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD0RA_1LE1RF_1LC0RE_1RE0LA_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_09 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LC_1LE0LF_1RF0RD_1LC1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD0RC_1RE0RF_1LF0LD_1RC1LG_0LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_10 : ~halts (TM_from_str "1RB1RG_0RC---_0LD1LC_1LE1RE_1RA0LF_0RD1LD_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD1RC_1RE1LE_1LA0RF_0LD1RD_1LC0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_11 : ~halts (TM_from_str "1RB1RG_0RC---_0LD1LD_1LE1LC_1RF0LE_0RA1RF_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD1RD_1RE1RC_1LF0RE_0LA1LF_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_12 : ~halts (TM_from_str "1RB1RG_0RC---_0LD1LD_1LE1LC_1RF0LE_0RA1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD1RD_1RE1RC_1LF0RE_0LA1LF_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_13 : ~halts (TM_from_str "1RB1RG_0RC---_0LD1LD_1RE0LC_0LE1RF_1LC1LG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD1RD_1LE0RC_0RE1LF_1RC1RG_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_14 : ~halts (TM_from_str "1RB1RG_0RC---_0LD1LD_1RE0LC_0LE1RF_1LC1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD1RD_1LE0RC_0RE1LF_1RC1LG_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_15 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0LC_1RE1RA_1LF0RD_1RA0LG_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0LD0RC_1LE1LA_1RF0LD_1LA0RG_0RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_16 : ~halts (TM_from_str "1RB1RG_0RC---_0RD1RE_1RE1RA_1LF0RD_1RA0LG_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0LD1LE_1LE1LA_1RF0LD_1LA0RG_0RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_17 : ~halts (TM_from_str "1RB1RG_0RC---_1LC0RD_0RA0LE_1LF1RB_1LG0LF_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RC0LD_0LA0RE_1RF1LB_1RG0RF_1LD1RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_18 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LA_1LE0RF_1RA1LF_0RD0LC_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0RA_1RE0LF_1LA1RF_0LD0RC_1RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_19 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LG_1LE0RC_1LF0LE_0RA1LD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0RG_1RE0LC_1RF0RE_0LA1RD_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_20 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LG_1LE1LD_0RA0LF_1RC0LF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0RG_1RE1RD_0LA0RF_1LC0RF_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_21 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RC_1LE0LC_0RA0LF_0RD0RG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LC_1RE0RC_0LA0RF_0LD0LG_1RF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1968_22 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RD_1LE0LA_1RF0LC_0RA0RG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LD_1RE0RA_1LF0RC_0LA0LG_0RE0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_23 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RF_0LE0LC_1RE0RF_1LC1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LF_0RE0RC_1LE0LF_1RC1LA_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1968_24 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RF_0LE0LC_1RE0RF_1LC1RA_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LF_0RE0RC_1LE0LF_1RC1LA_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
