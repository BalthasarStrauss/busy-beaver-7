(* CTL7D_3022.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3022) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_00 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD0LD_0RE0LC_1LB0RF_1RE1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD0RD_0LE0RC_1RB0LF_1LE1LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3022_01 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RB1LD_1LE0LB_0LF0LG_0RA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_1LB1RD_1RE0RB_0RF0RG_0LA1LB_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3022_02 : ~halts (TM_from_str "1RB1RB_1LC1RD_1LF0RB_1LE0RA_---0LB_0LA1LG_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LD_1RF0LB_1RE0LA_---0RB_0RA1RG_0RD1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3022_03 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RG1LD_1LE0LC_1LA1LB_0LA0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LG1RD_1RE0RC_1RA1RB_0RA0LA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3022_04 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD0LA_1LE0RF_1LA1LF_1LG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RD_1LD0RA_1RE0LF_1RA1RF_1RG0LB_1RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_05 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LA_1RB0LE_1LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RA_1LB0RE_1RC0RF_1RE1RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_06 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD0RG_1LE1RB_1LF0LE_1LA1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1LD0LG_1RE1LB_1RF0RE_1RA1RD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3022_07 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RF_1LE0LD_0RF1LF_1LD1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD0LF_1RE0RD_0LF1RF_1RD1LG_1LG0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_08 : ~halts (TM_from_str "1RB1RC_0LC---_0RD1RD_1LE1RG_0LF0LE_1LC1LD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LD1LD_1RE1LG_0RF0RE_1RC1RD_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_09 : ~halts (TM_from_str "1RB1RC_0LC---_1RF0RD_1RE0LF_1RF0RA_0LG1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LF0LD_1LE0RF_1LF0LA_0RG1LF_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3022_10 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE0LC_1LF1LG_0RA0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LF1RD_1RE0RC_1RF1RG_0LA0RG_1RC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_11 : ~halts (TM_from_str "1RB1RC_0LC0RF_---0LD_1LE1LD_0LF1LG_1RA1LA_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_---0RD_1RE1RD_0RF1RG_1LA1RA_0RE1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_12 : ~halts (TM_from_str "1RB1RC_0LC0RF_0RD1LD_1LE0LA_1RB0LB_1RD1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_0LD1RD_1RE0RA_1LB0RB_1LD1LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_13 : ~halts (TM_from_str "1RB1RC_0LC1LC_1LD1RD_0LE0RE_0RA0RF_1LG0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RC_1RD1LD_0RE0LE_0LA0LF_1RG0LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_14 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RD_0LE0LD_0RF1LE_1RA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD0LD_0RE0RD_0LF1RE_1LA0RF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_15 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD0LG_1LE0RA_1LF0LE_1RD0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LD_0RD0RG_1RE0LA_1RF0RE_1LD0RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_16 : ~halts (TM_from_str "1RB1RC_0RC1RE_1RD0LG_1RE1LD_1LF1RA_---1LC_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1LD0RG_1LE1RD_1RF1LA_---1RC_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_17 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LG0RD_1LE0RA_1LF0LA_---0LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0RG0LD_1RE0LA_1RF0RA_---0RC_0LB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_18 : ~halts (TM_from_str "1RB1RC_1LA1LF_1RF1LD_---0LE_1RA0LC_1LG0RA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_1LF1RD_---0RE_1LA0RC_1RG0LA_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_19 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0LD_1LE1LC_1RF0RA_---1RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0RD_1RE1RC_1LF0LA_---1LG_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_20 : ~halts (TM_from_str "1RB1RC_1LB0LC_1LD1RF_1RE0LG_1LD0RC_1RA---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0RC_1RD1LF_1LE0RG_1RD0LC_1LA---_1LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_21 : ~halts (TM_from_str "1RB1RC_1LC---_0LG0LD_0RE1LC_1RF0RC_1RA1RF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0RG0RD_0LE1RC_1LF0LC_1LA1LF_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3022_22 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD1LB_1RE0LF_0RD1RA_1LG1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD1RB_1LE0RF_0LD1LA_1RG1LE_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3022_23 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD1RA_1RF1LE_0LB1LF_1LA0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD1LA_1LF1RE_0RB1RF_1RA0LG_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3022_24 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LD0LB_1LE1LF_1LA1LG_1LD0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RD0RB_1RE1RF_1RA1RG_1RD0RD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
