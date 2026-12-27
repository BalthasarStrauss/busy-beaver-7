(* CTL7D_3492.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3492) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_00 : ~halts (TM_from_str "1RB---_0LB0RC_0LD1RF_1RE0LG_1RF0RD_1LG0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_0RD1LF_1LE0RG_1LF0LD_1RG0LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1LF_1LE1LF_0LF0LE_0LG0RB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD1RF_1RE1RF_0RF0RE_0RG0LB_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_02 : ~halts (TM_from_str "1RB---_0LC0RC_0RA1RD_1RE0RG_0LF1RE_1LG1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0LA1LD_1LE0LG_0RF1LE_1RG1RF_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_03 : ~halts (TM_from_str "1RB---_0LC0RC_1LE1RD_1RE0LE_0LF0RA_1RG1LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RE1LD_1LE0RE_0RF0LA_1LG1RG_0RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_04 : ~halts (TM_from_str "1RB---_0LC1LC_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_05 : ~halts (TM_from_str "1RB---_0LC1LF_1LA0LD_1LE1LD_1LB0LB_1LC0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1RA0RD_1RE1RD_1RB0RB_1RC0LG_1LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3492_06 : ~halts (TM_from_str "1RB---_0LC1RD_1RG0LD_1LE0RF_1LA0LB_0LG1RF_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1LG0RD_1RE0LF_1RA0RB_0RG1LF_0LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_07 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA0LD_0RD0RF_1RD1RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0RD1RC_1LA0RD_0LD0LF_1LD1LG_1LE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3492_08 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LF_1RE1RG_1LB0RB_0RD0LD_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1LD0RF_1LE1LG_1RB0LB_0LD0RD_0RF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE1RF_0LF0LE_0LG0LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE1LF_0RF0RE_0RG0RC_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_10 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1LC_1LE0LA_1LF0LG_1LB1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD1RC_1RE0RA_1RF0RG_1RB1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_11 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RG_1LB0RE_1LD1LF_0RB1LA_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LG_1RB0LE_1RD1RF_0LB1RA_1RF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_12 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RG_1LD0LE_0LA1RA_1LD0RB_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LG_1RD0RE_0RA1LA_1RD0LB_1RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_13 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_1LE0RA_1RG1LF_1LB1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RE_1RE0LA_1LG1RF_1RB1RE_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_14 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_0LA1RF_1RE1LB_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_0RA1LF_1LE1RB_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_15 : ~halts (TM_from_str "1RB---_0RC0RC_0RD1RA_1LE1LE_1LF0LD_1RG0LE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_0LD1LA_1RE1RE_1RF0RD_1LG0RE_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_16 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LD_1LE1RF_1RF0LC_0RB0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RD_1RE1LF_1LF0RC_0LB0LG_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_17 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE0LD_0RF0LC_1RF0RA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LB_0RE0RD_0LF0RC_1LF0LA_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_18 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_1RC0LG_1RF0RD_0RD1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LE_1LC0RG_1LF0LD_0LD1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_19 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RE_1LE1RA_1LF1RC_1LG1LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LE_1RE1LA_1RF1LC_1RG1RG_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_20 : ~halts (TM_from_str "1RB---_0RC1RA_1RD1RB_1RE0RG_1RF0RC_1LG0LF_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD1LB_1LE0LG_1LF0LC_1RG0RF_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_21 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RG_0LE0LC_1LF1LD_1LA0LD_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LG_0RE0RC_1RF1RD_1RA0RD_1LB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_22 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE1LB_0LF0LD_1LA0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE1RB_0RF0RD_1RA0LG_1RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3492_23 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RG_0LE0LD_1RF0LC_1RE0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LG_0RE0RD_1LF0RC_1LE0RB_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3492_24 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LE_0RE0RC_1LF0RD_0LG1RB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LD0RE_0LE0LC_1RF0LD_0RG1LB_1RB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
