(* CTL7D_2712.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2712) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_00 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RF1RD_1LE0RF_1LB1LE_1LD1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_1LF1LD_1RE0LF_1RB1RE_1RD1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_01 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RE1LD_1LC0LG_---1RF_0RG1RB_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LE1RD_1RC0RG_---1LF_0LG1LB_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_02 : ~halts (TM_from_str "1RB0RC_0LC0RD_1RG1LA_1LE1RA_1LF1LA_0RD0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1LG1RA_1RE1LA_1RF1RA_0LD0RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_03 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RF0LD_0RE0LC_1LF---_1LC1RG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1LF0RD_0LE0RC_1RF---_1RC1LG_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_04 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RA0LD_1LC1RE_1LE0LC_1LC1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LA0RD_1RC1LE_1RE0RC_1RC1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_05 : ~halts (TM_from_str "1RB0RC_0RC1LC_1RD0RF_1RE1LG_1LB0LA_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RC_1LD0LF_1LE1RG_1RB0RA_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_06 : ~halts (TM_from_str "1RB0RC_1LA0RA_0RF1LD_1LE0LB_0LC0LG_0LB1RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_0LF1RD_1RE0RB_0RC0RG_0RB1LC_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_07 : ~halts (TM_from_str "1RB0RC_1LA0RC_1RF0LD_1LE1RG_1RA0LE_1RD1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LC_1LF0RD_1RE1LG_1LA0RE_1LD1LB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_08 : ~halts (TM_from_str "1RB0RC_1LA1LE_0RG0LD_1LB1RF_0LC0RD_1RA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_0LG0RD_1RB1LF_0RC0LD_1LA0LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_09 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_0LC0LF_1LG1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_0RC0RF_1RG1RB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_1LE1RF_1LF0LE_1RB0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_1RE1LF_1RF0RE_1LB0RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RE0LD_0LC1LD_0RC1RF_1RG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LE0RD_0RC1RD_0LC1LF_1LG1LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_12 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LD0RD_0LE1LD_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RD0LD_0RE1RD_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_13 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RF1LD_0LE1LG_1LB0RD_0LF0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LF1RD_0RE1RG_1RB0LD_0RF0LA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_14 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LA1RD_0RC1LE_---0LF_1RD0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1RA1LD_0LC1RE_---0RF_1LD0RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_15 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_0LC0LE_0LF0LB_0RC1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA1RD_0RC0RE_0RF0RB_0LC1RG_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_16 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RE0LD_0LB1LD_0RG1RF_0RA1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LE0RD_0RB1RD_0LG1LF_0LA1LF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_17 : ~halts (TM_from_str "1RB0RC_1LC1RF_---1RD_1LE0LE_1LA1LD_1RG0RB_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_---1LD_1RE0RE_1RA1RD_1LG0LB_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2712_18 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LD0LC_1LE0LC_0RF1RE_0RA1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1RD0RC_1RE0RC_0LF1LE_0LA1LA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_19 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0LF_1LE1RA_1LF1LF_1RG0LC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD0RF_1RE1LA_1RF1RF_1LG0RC_0LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_20 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LB_1LC0RE_0RF1RG_1LD1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RC_1LD0RB_1RC0LE_0LF1LG_1RD1RA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_21 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LB_1LC1LE_0RF1RE_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RC_1LD0RB_1RC1RE_0LF1LE_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_22 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1RA_1RB1LE_1RA0LD_---1LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1RD1LA_1LB1RE_1LA0RD_---1RG_1LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_23 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1LC_1RE1LA_---0RF_1RG0LC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD1RC_1LE1RA_---0LF_1LG0RC_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2712_24 : ~halts (TM_from_str "1RB0RD_0LC---_0RF1LD_0LE1LD_1RC0LG_1LE1RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_0LF1RD_0RE1RD_1LC0RG_1RE1LG_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
