(* CTL7D_492.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 492) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_00 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD1LA_1RE1RA_1RF1LG_1LA---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD1RA_1LE1LA_1LF1RG_1RA---_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_01 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LA0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RA0RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_492_02 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RB_1LE0LF_1LA0RD_0LB---_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LB_1RE0RF_1RA0LD_0RB---_1RE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_03 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RD_0LE0LA_0LF1LE_0RA0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LD_0RE0RA_0RF1RE_0LA0RD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_04 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RE_1LE0LD_1LA0RF_1LC1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LE_1RE0RD_1RA0LF_1RC1LF_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_05 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD0LF_1RE0RG_1RF---_1LA1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD0RF_1LE0LG_1LF---_1RA1RF_1LA1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_492_06 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD1RD_0LE1RA_0LF---_0LG1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_0LD1LD_0RE1LA_0RF---_0RG1RG_0RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_07 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0RB_1LE0LF_1LF0LC_0LA0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD0LB_1RE0RF_1RF0RC_0RA0RC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_08 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0RE_1LE0LF_0RC1LA_---1LC_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD0LE_1RE0RF_0LC1RA_---1RC_0RB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_09 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0RE_1LE0LF_0RC1LA_---1LC_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD0LE_1RE0RF_0LC1RA_---1RC_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_10 : ~halts (TM_from_str "1RB0LG_0RC1RD_0LD---_1LE1RA_1LF0LB_1LA1RG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_0RD---_1RE1LA_1RF0RB_1RA1LG_0LE0LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_11 : ~halts (TM_from_str "1RB0LG_0RC1RD_0LD1RF_1LE0LB_1RA0LE_0RA0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_0RD1LF_1RE0RB_1LA0RE_0LA0LF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_492_12 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA1LE_1LC0RF_0LC1LC_---1RG_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA1RE_1RC0LF_0RC1RC_---1LG_1LB0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_13 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA1RF_1LE0RF_---1LC_1RB0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA1LF_1RE0LF_---1RC_1LB0RB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_14 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD0LF_0LE0LA_---0LF_1RG1LF_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD0RF_0RE0RA_---0RF_1LG1RF_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_15 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD1RA_0RE0LC_---1RF_0LA1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD1LA_0LE0RC_---1LF_0RA1RD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_16 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD---_1LB1LB_1LD0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_0RD---_1RB1RB_1RD0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_17 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD0LB_0RB---_1RF0LE_1LA0RD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD0RB_0LB---_1LF0RE_1RA0LD_1RB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_18 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD1RE_0RB---_1RF0LE_1LA0RD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD1LE_0LB---_1LF0RE_1RA0LD_1RB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_19 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD0RF_0LB---_1LF1RF_0LA1LF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD0LF_0RB---_1RF1LF_0RA1RF_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_20 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD1RB_1LE---_0LA0LF_0RD1LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD1LB_1RE---_0RA0RF_0LD1RG_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_21 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD---_1LD0LE_1RA0LA_1RG0LE_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD---_1RD0RE_1LA0RA_1LG0RE_1LB1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_492_22 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0LE_0RE1RG_1LB---_0RA1LG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD0RE_0LE1LG_1RB---_0LA1RG_1LA1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_492_23 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1LD_1LE0LA_1LA0RA_---1RE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD1RD_1RE0RA_1RA0LA_---1LE_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_492_24 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RB_1LE---_0LA1LC_1LG1RA_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LB_1RE---_0RA1RC_1RG1LA_1RC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
