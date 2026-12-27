(* CTL7D_3767.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3767) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_00 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LD0LC_1RE1RF_1RE0RA_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0RD0RC_1LE1LF_1LE0LA_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_01 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0LA1RE_0RF1RG_---0RD_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0RA1LE_0LF1LG_---0LD_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_02 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0LE1RE_0RF1RG_---1RB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0RE1LE_0LF1LG_---1LB_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_03 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RG1LD_0RE0LB_0RA0LF_0LB---_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1LG1RD_0LE0RB_0LA0RF_0RB---_1LE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_04 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LA1RD_0RC1LE_---0LF_1RD0LD_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1RA1LD_0LC1RE_---0RF_1LD0RD_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3767_05 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RA0LD_0LE0LB_1RF1LD_1RG---_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0LA0RD_0RE0RB_1LF1RD_1LG---_1LC1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_06 : ~halts (TM_from_str "1RB1RG_1LC1RE_---0LD_1RA1LG_0LF0RB_1LG0RD_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_---0RD_1LA1RG_0RF0LB_1RG0LD_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_07 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RE0LD_0LC0LB_1RA1LF_0RA---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LE0RD_0RC0RB_1LA1RF_0LA---_1LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_0LE0LD_1RE0RF_1RA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_0RE0RD_1LE0LF_1LA0RF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_09 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RE_1LF0LC_0RF0LD_1RA1LD_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LE_1RF0RC_0LF0RD_1LA1RD_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_10 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD0RB_1LF1LE_0RE0LD_0RA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD0LB_1RF1RE_0LE0RD_0LA0RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_11 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0LB_0RG1LE_1RA1LF_1RG1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0RB_0LG1RE_1LA1RF_1LG1RC_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_12 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1LE_---1LB_1RF1RE_1LG0RD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1RE_---1RB_1LF1LE_1RG0LD_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_13 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD0RD_1RF0LE_1LD1LE_0RA0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_0RD0LD_1LF0RE_1RD1RE_0LA0LB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_14 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LD0RA_---1LE_0LG0LF_0RE0LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_0RD0LA_---1RE_0RG0RF_0LE0RD_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3767_15 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LC_1LE0LD_0LF0LD_1LG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RC_1RE0RD_0RF0RD_1RG---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
