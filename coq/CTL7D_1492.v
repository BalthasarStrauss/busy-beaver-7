(* CTL7D_1492.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1492) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_00 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_0LG1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_0RG1RE_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_01 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_0LG1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_0RG1RE_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_02 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_0LG1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_0RG1RE_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_03 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_1LG1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_1RG1RE_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_04 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_1LG1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_1RG1RE_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_05 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_1LG1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_1RG1RE_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_06 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_1LG1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_1RG1RE_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_07 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_1LG1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_1RG1RE_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_08 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RF_1RA0LE_0RC0LD_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LF_1LA0RE_0LC0RD_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_09 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RF_1RA0LE_1RB0LD_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LF_1LA0RE_1LB0RD_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_10 : ~halts (TM_from_str "1RB1RC_1RC0RC_1RD0RB_1LE1LF_0LG0LD_1RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1LD0LB_1RE1RF_0RG0RD_1LA0RF_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_11 : ~halts (TM_from_str "1RB1RC_1RC0RD_0LD0LC_1RF1LE_0RG0LD_1LD---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_0RD0RC_1LF1RE_0LG0RD_1RD---_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_12 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LB0LE_---1LE_1LC1LF_0RG0RC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1RB0RE_---1RE_1RC1RF_0LG0LC_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1492_13 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LB0LG_1RG1LE_1LF1RC_1RB0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1RB0RG_1LG1RE_1RF1LC_1LB0RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_14 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LD0RA_1RF1LE_0LG1LD_---0RE_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1RD0LA_1LF1RE_0RG1RD_---0LE_0LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_15 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LD0RF_1LB1LE_1RA0LD_1RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1RD0LF_1RB1RE_1LA0RD_1LG1LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_16 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LD1RF_0RF0LE_0LA1LB_1RA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1RD1LF_0LF0RE_0RA1RB_1LA1RG_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_17 : ~halts (TM_from_str "1RB1RC_1RC0RF_0RD0LD_1LE1RB_0LF0LC_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_0LD0RD_1RE1LB_0RF0RC_1LG0RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1492_18 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0LF_1RE1LE_0LA0LD_1RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD0RF_1LE1RE_0RA0RD_1LG1LA_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_19 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RG_1RE0LE_1RF0LD_1LG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD0LG_1LE0RE_1LF0RD_1RG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_20 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1LC_1LA0LE_0RG0LD_1LG1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1RC_1RA0RE_0LG0RD_1RG1LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_21 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1LE_0RB1LA_0LD0LC_1RG1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1RE_0LB1RA_0RD0RC_1LG1LA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_22 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1LE_0RB1LA_0LD0LC_1RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1RE_0LB1RA_0RD0RC_1LG1LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_23 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RA_1LE0LD_0LF0LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LA_1RE0RD_0RF0RG_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1492_24 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RB_1RC1LE_0LA0LD_1RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LB_1LC1RE_0RA0RD_1LG1LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
