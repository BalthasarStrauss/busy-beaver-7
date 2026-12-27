(* CTL7D_5492.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5492) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_00 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RE0LD_1RE1LG_1LF1RE_---1LC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0LE0RD_1LE1RG_1RF1LE_---1RC_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_01 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_1LE0LF_0RD---_0RF1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RG1RD_1RE0RF_0LD---_0LF1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_02 : ~halts (TM_from_str "1RB1LC_1LC1RB_0RB1LD_1LE0LF_0RD---_0LG1LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0LB1RD_1RE0RF_0LD---_0RG1RA_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_03 : ~halts (TM_from_str "1RB1LC_1LC1RB_0RD1LD_1LE0LF_0RA---_0LG1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0LD1RD_1RE0RF_0LA---_0RG1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_04 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD0RB_0LA1LE_1LG0LF_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_1RD0LB_0RA1RE_1RG0RF_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_05 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RB_1RA0LE_1LA0LF_0LC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0LB_1LA0RE_1RA0RF_0RC1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_06 : ~halts (TM_from_str "1RB1LD_0LC1LE_1RD0RC_1LB0RF_0LA0LG_0RE1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RE_1LD0LC_1RB0LF_0RA0RG_0LE1LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_07 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD---_1LE0LF_1RB1RA_0RF1LA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_0RD---_1RE0RF_1LB1LA_0LF1RA_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_08 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LA_0LE1LD_1RF---_1LF1RG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RA_0RE1RD_1LF---_1RF1LG_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_09 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0RB_1RE0LF_1LA---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD0LB_1LE0RF_1RA---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1RE0RF_1RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1LE0LF_1LG0LD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_11 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_1LG0LC_0RF0RB_---0RB_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LE1RA_1RG0RC_0LF0LB_---0LB_0RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5492_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0RE_1LA0LD_1LF0LA_1LF0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD0LE_1RA0RD_1RF0RA_1RF0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA---_0RE0LD_1LC0RE_1LF1RG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA---_0LE0RD_1RC0LE_1RF1LG_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5492_14 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD0RG_0RE1LE_0RB1LF_1LA0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD0LG_0LE1RE_0LB1RF_1RA0RD_---1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_15 : ~halts (TM_from_str "1RB1LE_0LC1RB_1LE1RD_1LA0RD_0RC0LF_---1LG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LB_1RE1LD_1RA0LD_0LC0RF_---1RG_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_16 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD1RF_1LE0LE_---1LB_0LB1RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RD1LF_1RE0RE_---1RB_0RB1LG_1RA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_17 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD---_1LA1RF_0RD0LG_1RC1RG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD---_1RA1LF_0LD0RG_1LC1LG_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_18 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD---_0LD1RA_1LF0RB_1RG0RF_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD---_0RD1LA_1RF0LB_1LG0LF_0RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_19 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LB_1LA1RD_1LC1LF_1LB0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0RB_1RA1LD_1RC1RF_1RB0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_20 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD0LB_1LE1RC_---1LF_1LG0RF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1LD0RB_1RE1LC_---1RF_1RG0LF_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_21 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0LA_1LB1RE_1RB0LF_0RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0RA_1RB1LE_1LB0RF_0LG1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_22 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RE_0LB1RC_1LF0RB_0LG---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA0LE_0RB1LC_1RF0LB_0RG---_1RC0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_23 : ~halts (TM_from_str "1RB1LE_0RC1RC_0LD0RF_1LA1RD_0RD0LA_1LA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_0RD0LF_1RA1LD_0LD0RA_1RA0LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5492_24 : ~halts (TM_from_str "1RB1LE_1LC0LE_0RD0LB_1RG0RA_0LC0RF_1RA0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RE_0LD0RB_1LG0LA_0RC0LF_1LA0RC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
