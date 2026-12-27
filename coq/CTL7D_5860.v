(* CTL7D_5860.v — 18 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5860) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_00 : ~halts (TM_from_str "1RB1RG_0LC0RG_1RG0LD_1LE---_1LF0LB_1LA0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1LG0RD_1RE---_1RF0RB_1RA0RB_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_01 : ~halts (TM_from_str "1RB1RG_0LC1RD_0RD0LB_0RE1RG_1RF---_1LC1RA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_0LD0RB_0LE1LG_1LF---_1RC1LA_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_02 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1LA_1LE0LF_0RF1LF_1RA1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD1RA_1RE0RF_0LF1RF_1LA1RC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_03 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0LA_0LD0LE_0RA0LF_1RF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0RA_0RD0RE_0LA0RF_1LF1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_04 : ~halts (TM_from_str "1RB1RG_1LC---_0RD1LC_1LE1LD_1LF1RE_0RG0LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LD1RC_1RE1RD_1RF1LE_0LG0RC_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_05 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LD0LB_0RE1LB_0RF0LA_0RA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RD0RB_0LE1RB_0LF0RA_0LA1LE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_06 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RE0LD_0LB0RC_0RA0RF_0LC1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LE0RD_0RB0LC_0LA0LF_0RC1LD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_1LE1RA_1LF0LB_0RD0LF_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_1RE1LA_1RF0RB_0LD0RF_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RA0RD_0LF1LE_0LD0RB_1LC0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LA0LD_0RF1RE_0RD0LB_1RC0LE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_09 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RD0LB_1LG1RE_1RF1RD_---0RD_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0LD0RB_1RG1LE_1LF1LD_---0LD_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_10 : ~halts (TM_from_str "1RB1RG_1LC1RA_---1LD_0LE0LD_1LF0RG_0RE0LC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_---1RD_0RE0RD_1RF0LG_0LE0RC_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_11 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_1LC1LF_0LD0RC_0RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_1RC1RF_0RD0LC_0LA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_12 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RA_1LF1LE_0LF0LE_0RA0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD0LA_1RF1RE_0RF0RE_0LA0LG_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_13 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RG_1LG0LE_0RG0LF_0LD0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LG_1RG0RE_0LG0RF_0RD0RC_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5860_14 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD1RG_0LE1RF_1LB0RC_1LD0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD1LG_0RE1LF_1RB0LC_1RD0LE_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_15 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RA_0RC0LE_0LD0LF_1LB0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LA_0LC0RE_0RD0RF_1RB0RD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_16 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RF_1LA0LE_1LC0LD_0RE1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD0LF_1RA0RE_1RC0RD_0LE1LF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5860_17 : ~halts (TM_from_str "1RB1RG_1RC1LG_0LD0RA_---1LE_1LF0LE_1RF0LC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RG_0RD0LA_---1RE_1RF0RE_1LF0RC_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
