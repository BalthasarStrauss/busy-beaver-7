(* CTL7D_6512.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6512) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_00 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RA0RD_1RE0RE_1LF0RA_0LG---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_0LA0LD_1LE0LE_1RF0LA_0RG---_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6512_01 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RD0LC_0LB1RE_1RF0RF_1LD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0LD0RC_0RB1LE_1LF0LF_1RD1LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_02 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RD0LB_1RF1LE_0LG0RA_0RE---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LD0RB_1LF1RE_0RG0LA_0LE---_1RB0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_03 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RA1RD_1LC0RE_1LF0RB_0LF0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_0LA1LD_1RC0LE_1RF0LB_0RF0RD_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_04 : ~halts (TM_from_str "1RB1RC_1RC0RE_1RD1LC_1LA0LD_1LF0RB_1LG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1LD1RC_1RA0RD_1RF0LB_1RG---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_05 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LG_1LE1RE_0LG0LF_0LD0RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1LD0RG_1RE1LE_0RG0RF_0RD0LA_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6512_06 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LD1RF_1LE0LE_0LA0LC_0RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LA_1RD1LF_1RE0RE_0RA0RC_0LA1LG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_07 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LE0LD_1RA1RC_1RD0LE_0RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RE0RD_1LA1LC_1LD0RE_0LG---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RF0LD_1LA1RG_1LB0RE_---1RD_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LF0RD_1RA1LG_1RB0LE_---1LD_0RC1LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_09 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE0LD_1LC0LC_1RF0RC_0RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RE0RD_1RC0RC_1LF0LC_0LG---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_10 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LB1LD_0RB0RA_1RF---_0RG0RB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RB1RD_0LB0LA_1LF---_0LG0LB_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_11 : ~halts (TM_from_str "1RB1RE_1RC0RB_1RD0RF_1LE0RC_0RA1LD_0LD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_1LD0LF_1RE0LC_0LA1RD_0RD0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD1RD_0LE0RC_1RA0LD_1RB1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD1LD_0RE0LC_1LA0RD_1LB1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_13 : ~halts (TM_from_str "1RB1RF_1LC0RF_---0LD_1LE0LG_0RA1RD_1RA1RE_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_---0RD_1RE0RG_0LA1LD_1LA1LE_0RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_14 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RB0RB_1LE0RF_1LC0LB_1RA---_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LB0LB_1RE0LF_1RC0RB_1LA---_0LD1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_15 : ~halts (TM_from_str "1RB1RG_1LC1RF_---1LD_0LE0LB_1RA1RG_1LF0LA_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---1RD_0RE0RB_1LA1LG_1RF0RA_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6512_16 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RF_1LE0LA_0LF---_0RB0LB_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LF_1RE0RA_0RF---_0LB0RB_0RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
