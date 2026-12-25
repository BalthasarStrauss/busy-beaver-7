(* CTL7D_261.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 261) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_00 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LA_0RE0RD_1RF1RC_1LF1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RA_0LE0LD_1LF1LC_1RF1LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_261_01 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LA_1LE0RC_---1LF_1RB0LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD1RA_1RE0LC_---1RF_1LB0RD_1RC1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_02 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LF_1LE0LE_0RF0RD_0LD1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD1RF_1RE0RE_0LF0LD_0RD1LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_03 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD0LG_1LE1LC_0LF0LE_1RF0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1RD0RG_1RE1RC_0RF0RE_1LF0LB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_04 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD1LG_1LE1LC_0LF0LE_1RF0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1RD1RG_1RE1RC_0RF0RE_1LF0LB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_05 : ~halts (TM_from_str "1RB0LC_1LB0RA_1RD0RA_0RE---_1LF1RC_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1LD0LA_0LE---_1RF1LC_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_06 : ~halts (TM_from_str "1RB0LC_1LB1LA_1RD1LG_0RE1RE_1LF0RD_0LB0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RA_1LD1RG_0LE1LE_1RF0LD_0RB0RE_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_07 : ~halts (TM_from_str "1RB0LC_1LB1RC_1LE0LD_---1LC_0RF1RG_1LA0LF_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_1RE0RD_---1RC_0LF1LG_1RA0RF_1LF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_08 : ~halts (TM_from_str "1RB0LC_1LC---_0LA1LD_1RE1LC_0LA0RF_1RG1RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0RA1RD_1LE1RC_0RA0LF_1LG1LF_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_09 : ~halts (TM_from_str "1RB0LC_1LC---_0LA1LD_1RE1LC_0RD0RF_1RG1RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0RA1RD_1LE1RC_0LD0LF_1LG1LF_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_10 : ~halts (TM_from_str "1RB0LC_1LC---_0LD0LD_1RE0LG_1RF1LE_1LD0RE_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0RD0RD_1LE0RG_1LF1RE_1RD0LE_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_11 : ~halts (TM_from_str "1RB0LC_1LC---_1LA1RD_1LF1RE_0RD0RG_0LA0LD_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RA1LD_1RF1LE_0LD0LG_0RA0RD_1LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_12 : ~halts (TM_from_str "1RB0LC_1LC---_1LD0LD_1RE1LC_0RF1RG_1LF1RD_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RD0RD_1LE1RC_0LF1LG_1RF1LD_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_13 : ~halts (TM_from_str "1RB0LC_1LC---_1LE1LD_0LE1LC_0RF1LA_1RG1RF_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RE1RD_0RE1RC_0LF1RA_1LG1LF_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_14 : ~halts (TM_from_str "1RB0LC_1LC---_1RD1LC_0RC1RE_1RG1LF_0LE0LA_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LD1RC_0LC1LE_1LG1RF_0RE0RA_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_15 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_0LB0RG_0RF1LE_0RD0LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_0RB0LG_0LF1RE_0LD0RC_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_16 : ~halts (TM_from_str "1RB0LC_1LC---_1RF1LD_1RE0LD_1LC1LE_1RA1RG_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LF1RD_1LE0RD_1RC1RE_1LA1LG_1LG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_17 : ~halts (TM_from_str "1RB0LC_1LC---_1RF1RD_0LE1LD_0RF0LF_0RG1LA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LF1LD_0RE1RD_0LF0RF_0LG1RA_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_18 : ~halts (TM_from_str "1RB0LC_1LC0LA_1LE0RD_0RF1RC_0LA0LC_1LG1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RA_1RE0LD_0LF1LC_0RA0RC_1RG1LG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_19 : ~halts (TM_from_str "1RB0LC_1LC0LA_1RE1LD_1LA0RG_1RF---_1RG1RC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RA_1LE1RD_1RA0LG_1LF---_1LG1LC_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_20 : ~halts (TM_from_str "1RB0LC_1LC0LA_1RF0LD_1RA0RE_1LB1RE_---1LG_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RA_1LF0RD_1LA0LE_1RB1LE_---1RG_1LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_21 : ~halts (TM_from_str "1RB0LC_1LC0LA_1RF0LD_1RA0RE_1LB1RE_---1RG_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RA_1LF0RD_1LA0LE_1RB1LE_---1LG_1LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_22 : ~halts (TM_from_str "1RB0LC_1LC0LA_1RF0LD_1RE1LA_1LD0RA_1RG---_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RA_1LF0RD_1LE1RA_1RD0LA_1LG---_0LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_23 : ~halts (TM_from_str "1RB0LC_1LC0LB_0RD1LA_---1LE_1RF0RG_0RB1RE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_0LD1RA_---1RE_1LF0LG_0LB1LE_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_261_24 : ~halts (TM_from_str "1RB0LC_1LC0LB_0RD1LA_---1LE_1RF0RG_0RB1RE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_0LD1RA_---1RE_1LF0LG_0LB1LE_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
