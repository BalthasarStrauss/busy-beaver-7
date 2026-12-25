(* CTL7D_235.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 235) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_00 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_01 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_02 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RB_---0LE_0LG1RA_1RG0RC_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LB_---0RE_0RG1LA_1LG0LC_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_03 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD1RA_1LE0LD_0LF1LE_1RG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD1LA_1RE0RD_0RF1RE_1LG0RF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_235_04 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD1RG_---0LE_0LG1LF_1RE0RD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD1LG_---0RE_0RG1RF_1LE0LD_1RA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_05 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD1RG_0LE1LD_1RA1RE_---1RC_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD1LG_0RE1RD_1LA1LE_---1LC_0RG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_06 : ~halts (TM_from_str "1RB0LA_1RC0RF_1RD0LA_0LE1RG_0LF1LE_0RA1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1LD0RA_0RE1LG_0RF1RE_0LA1LF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_07 : ~halts (TM_from_str "1RB0LA_1RC0RF_1RD0LA_0LE1RG_0LF1LE_0RA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1LD0RA_0RE1LG_0RF1RE_0LA1LF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_08 : ~halts (TM_from_str "1RB0LA_1RC0RF_1RD0LA_0LE1RG_0LF1LE_0RA1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1LD0RA_0RE1LG_0RF1RE_0LA1LF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_09 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD0RA_0LE0LD_1LF1LD_0RF1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD0LA_0RE0RD_1RF1RD_0LF1RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_10 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD0RA_0LE0LD_1LF1LD_1RB1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD0LA_0RE0RD_1RF1RD_1LB1RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_11 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD1RA_0RE0RB_1LE1LF_1RC1LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD1LA_0LE0LB_1RE1RF_1LC1RF_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_12 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD1RA_0RE0RB_1LE1LF_1RC1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD1LA_0LE0LB_1RE1RF_1LC1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_13 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD1RA_0RE0RB_1LE1LF_1RC1LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD1LA_0LE0LB_1RE1RF_1LC1RF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_14 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0LE_1RE0LD_0LF0RF_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0RE_1LE0RD_0RF0LF_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_15 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0LE_1RE0LD_0LF0RF_0RA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0RE_1LE0RD_0RF0LF_0LA0RC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_16 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RA_1LA1LE_0LA0RF_---0LC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LA_1RA1RE_0RA0LF_---0RC_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_17 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RF_0LE0LD_1LB0LA_0RA---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LF_0RE0RD_1RB0RA_0LA---_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_18 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RF_0LE0LD_1LB0LA_0RA---_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LF_0RE0RD_1RB0RA_0LA---_0LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_19 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RF_0LE0LD_1LB0LA_0RA---_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LF_0RE0RD_1RB0RA_0LA---_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_235_20 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RF_1RA1LE_0LF0RD_1RB1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LF_1LA1RE_0RF0LD_1LB1LD_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_21 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1LF_0LA0LE_1LC0RE_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD1RF_0RA0RE_1RC0LE_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_22 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0RA_0LE1LD_1LB1LF_0RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0LA_0RE1RD_1RB1RF_0LC1RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_23 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0RD_1LE0RF_1LF1LA_1LB0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0LD_1RE0LF_1RF1RA_1RB0RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_24 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1RA_1LE1LB_1LF0LF_1RA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD1LA_1RE1RB_1RF0RF_1LA0RE_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
