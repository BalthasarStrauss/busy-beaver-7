(* CTL7D_6492.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6492) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_00 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD1RC_1LE0LE_1LA0LF_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LC_1LD1LC_1RE0RE_1RA0RF_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_01 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RC1LD_0LB0LE_1LD1RF_0RA1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LC1RD_0RB0RE_1RD1LF_0LA1LB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6492_02 : ~halts (TM_from_str "1RB0RG_0LC1LF_0RD1LC_0LE1LB_0RA---_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RF_0LD1RC_0RE1RB_0LA---_0LG1LF_1LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6492_03 : ~halts (TM_from_str "1RB0RG_0LC1RF_0RD1LC_0LE1LB_0RA---_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_0LD1RC_0RE1RB_0LA---_0LG1LF_1LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_04 : ~halts (TM_from_str "1RB0RG_0RC0LC_0LD1RA_1LE1LD_1RC0LF_0LD1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_0RD1LA_1RE1RD_1LC0RF_0RD1RE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_05 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD1RG_1LE1RA_1LB0LF_1LE---_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RG_1RD1LG_1RE1LA_1RB0RF_1RE---_1RD0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_06 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF0RB_1LE1RF_0LB0LD_0RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LF0LB_1RE1LF_0RB0RD_0LA0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6492_07 : ~halts (TM_from_str "1RB0RG_1LC1RB_---0LD_1RE1LD_1RC1RF_0RA0LC_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_---0RD_1LE1RD_1LC1LF_0LA0RC_1LE1RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_08 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RC_1RA0LE_---1LF_0LD0LF_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LC_1LA0RE_---1RF_0RD0RF_1LD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_09 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0LF_1RF0LE_1LD0LB_1LE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RB0RF_1LF0RE_1RD0RB_1RE0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_10 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0LD_1RA0LC_1RA1RF_0RE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0RD_1LA0RC_1LA1LF_0LE1LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_11 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RA_1LE1RG_---0LA_1LG1LB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD0LA_1RE1LG_---0RA_1RG1RB_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_12 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1RE---_1LF0LF_1LB0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1LE---_1RF0RF_1RB0RE_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6492_13 : ~halts (TM_from_str "1RB1LB_0LC1RD_0RA1LC_0RE1RD_1RF1RG_0RB---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_0LA1RC_0LE1LD_1LF1LG_0LB---_1LB0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_14 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RE_0RE0LG_1RF1RG_1LG1RC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LE_0LE0RG_1LF1LG_1RG1LC_1LA0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6492_15 : ~halts (TM_from_str "1RB1LC_1LC0LB_0RD1LB_0RA1RE_0RF1RD_0LA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_0LD1RB_0LA1LE_0LF1LD_0RA1LG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_16 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LE_1LE0LA_0LB0RF_0RG0RA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0RE_1RE0RA_0RB0LF_0LG0LA_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_17 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD0RA_1LG1LE_0LF0LF_1LA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_0RD0LA_1RG1RE_0RF0RF_1RA0RB_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_18 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD0RG_1LE0LG_0RF1RB_0LC1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RD0LG_1RE0RG_0LF1LB_0RC1LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_19 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD0RG_1LE0LG_0RF1RB_1LF1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RD0LG_1RE0RG_0LF1LB_1RF1LE_1RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6492_20 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LF0RA_0LE---_0LB0LB_0RG1LA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RF0LA_0RE---_0RB0RB_0LG1RA_1RE1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_21 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RD0LC_0RE0RB_0LB1RF_1RA---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LD0RC_0LE0LB_0RB1LF_1LA---_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_22 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0LE_1LB0LD_1LD0RF_1RB---_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA0RE_1RB0RD_1RD0LF_1LB---_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_23 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD0RF_0LA1LE_1LD---_1LA0LG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_0RD0LF_0RA1RE_1RD---_1RA0RG_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6492_24 : ~halts (TM_from_str "1RB1LE_0RC1LC_1RD0LA_0RE0RB_1LA1RF_---1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1LD0RA_0LE0LB_1RA1LF_---1LG_1RC0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
