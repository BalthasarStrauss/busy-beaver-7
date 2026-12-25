(* CTL7D_672.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 672) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_00 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1LB1LF_1LC1RA_1LG---_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1RB1RF_1RC1LA_1RG---_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_01 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG0LD_1RE0RE_1LF---_1LE1LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG0RD_1LE0LE_1RF---_1RE1RB_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_02 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG0LD_1RE1LC_1LE1LF_0LC---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG0RD_1LE1RC_1RE1RF_0RC---_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_672_03 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1RE1LG_1LF0LB_1RA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_0RD0LF_1LE1RG_1RF0RB_1LA0RE_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_04 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1LF_1LE1LB_0RD1LC_1RA---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_0RD1RF_1RE1RB_0LD1RC_1LA---_1RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_05 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD1RF_0LE0LD_1RA0LC_0RE0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LC_1RD1LF_0RE0RD_1LA0RC_0LE0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_06 : ~halts (TM_from_str "1RB0RA_0RC1LC_1LD0RG_1LE0LD_0LA1LF_0LB---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RC_1RD0LG_1RE0RD_0RA1RF_0RB---_0LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_07 : ~halts (TM_from_str "1RB0RA_1LC0LB_1RE0LD_1LB0RA_0RF0RC_0LA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_1LE0RD_1RB0LA_0LF0LC_0RA1LG_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_08 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0RD_0LA0LE_1LF---_0LG1LC_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0LD_0RA0RE_1RF---_0RG1RC_1RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_09 : ~halts (TM_from_str "1RB0RA_1LC0RG_---0LD_1LE0RD_0LF0LB_1RG0LF_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_---0RD_1RE0LD_0RF0RB_1LG0RF_1LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LE0LD_1LC1LC_1RA0LC_0RG---_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_0RE0RD_1RC1RC_1LA0RC_0LG---_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_11 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD1LG_1RA0RE_1RD0LF_1LE0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD1RG_1LA0LE_1LD0RF_1RE0RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_12 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD0RA_1LE0LC_1RC1LF_1LE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD0LA_1RE0RC_1LC1RF_1RE0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_13 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0LA_1RE0LE_0RF1LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0RA_1LE0RE_0LF1RG_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_14 : ~halts (TM_from_str "1RB0RB_1LC0LA_1LF1RD_---0RE_1RC1RA_0LG0LF_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RA_1RF1LD_---0LE_1LC1LA_0RG0RF_1LG1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_15 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LD1RC_1LC0LE_---1LF_1LG1RD_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1RD1LC_1RC0RE_---1RF_1RG1LD_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_16 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RG1LD_1RA0LE_1RF0LC_0LG---_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LG1RD_1LA0RE_1LF0RC_0RG---_1LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_17 : ~halts (TM_from_str "1RB0RB_1LC1LD_0RD1LB_1RG0RE_0RF1RA_1RC---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0LD1RB_1LG0LE_0LF1LA_1LC---_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_18 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RD0LD_0RA1RD_0LG0RF_---1LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0LD0RD_0LA1LD_0RG0LF_---1RG_1RB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_19 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_1LG1LE_---0LF_1RD0LD_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_1RG1RE_---0RF_1LD0RD_0LA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_20 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RF0LD_1RE0LE_0RB0LG_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0LF0RD_1LE0RE_0LB0RG_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_21 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_1LE1RA_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_1RE1LA_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_22 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0RD_1RB1LE_1LD0LA_0RG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RD0LD_1LB1RE_1RD0RA_0LG1LA_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_23 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1LD_0RE1RB_---0LF_1RG0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1RD_0LE1LB_---0RF_1LG0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_672_24 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD1RA_1LE0LE_1RF0LD_1LC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD1LA_1RE0RE_1LF0RD_1RC0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
