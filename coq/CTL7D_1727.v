(* CTL7D_1727.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1727) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1727_00 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LF0RD_1RF1LE_0LD0LA_0RG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1RF0LD_1LF1RE_0RD0RA_0LG1LE_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1727_01 : ~halts (TM_from_str "1RB1RB_1LC1LE_0RD0LB_1RA1RE_1RF1LC_---0RG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RE_0LD0RB_1LA1LE_1LF1RC_---0LG_1RA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_02 : ~halts (TM_from_str "1RB1RB_1LC1RA_1LE0LD_1RD0RB_1LG1LF_---0LC_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LA_1RE0RD_1LD0LB_1RG1RF_---0RC_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_03 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LG1LD_1LE0LA_1RA0LF_1RC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1RG1RD_1RE0RA_1LA0RF_1LC0LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_04 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RE1LD_0LE0LC_0RA1RB_0RG1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LE1RD_0RE0RC_0LA1LB_0LG1LE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1727_05 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RG1LD_1LE0LC_1LA1LB_0LA0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LG1RD_1RE0RC_1RA1RB_0RA0LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_06 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD1RC_1LE1RG_1RB0LF_1LE0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RD_1LD1LC_1RE1LG_1LB0RF_1RE0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_07 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD0LA_1LE0RG_1RB0LF_1LE0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1LD0RA_1RE0LG_1LB0RF_1RE0RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_08 : ~halts (TM_from_str "1RB1RB_1RC0RG_0LD0RD_1RF0LE_1LD1LE_0RA0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_0RD0LD_1LF0RE_1RD1RE_0LA0LB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_09 : ~halts (TM_from_str "1RB1RB_1RC1RD_0LC0RD_1LE0LG_1RB0LF_1RA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_0RC0LD_1RE0RG_1LB0RF_1LA0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_10 : ~halts (TM_from_str "1RB1RC_0LA1LB_1LD1RF_---1LE_1LF0RB_1RA1LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RB_1RD1LF_---1RE_1RF0LB_1LA1RG_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_11 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB1RE_1LE0LA_1RA1LF_0LG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB1LE_1RE0RA_1LA1RF_0RG0LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_12 : ~halts (TM_from_str "1RB1RC_0LC---_0RD1RD_1LE1RG_0LF0LE_1RF1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LD1LD_1RE1LG_0RF0RE_1LF1RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_13 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LD1LC_0RE1LF_1RA1LA_---0LG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LE_1RD1RC_0LE1RF_1LA1RA_---0RG_0RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_14 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LF_1RE1LD_1LF0LC_1RA0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD0RF_1LE1RD_1RF0RC_1LA0RG_1RC0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_15 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LA1RA_---1LE_---1LF_1LG0LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1RA1LA_---1RE_---1RF_1RG0RF_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_16 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD1RA_1LE0LE_1LB0LA_---0LG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1RD1LA_1RE0RE_1RB0RA_---0RG_0LD0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_17 : ~halts (TM_from_str "1RB1RC_0RC1RC_1LD0RD_0LA0LE_1RA1LF_0LB1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LC_1RD0LD_0RA0RE_1LA1RF_0RB1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1727_18 : ~halts (TM_from_str "1RB1RC_0RC1RE_1RD1RF_0LB0RA_1LF---_1RA0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1LD1LF_0RB0LA_1RF---_1LA0RG_0RF1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_19 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD1RC_0LA1LE_1LA0LD_1RG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD1LC_0RA1RE_1RA0RD_1LG0LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_20 : ~halts (TM_from_str "1RB1RC_1LA---_0LG0RD_1RE1LF_0RF1RA_1LG1RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0RG0LD_1LE1RF_0LF1LA_1RG1LF_1RA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_21 : ~halts (TM_from_str "1RB1RC_1LA0RC_1LF1RD_0LE1RB_---0RC_1LG1LD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_1RF1LD_0RE1LB_---0LC_1RG1RD_1RB0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_22 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RG0RD_1LE1RA_1LF1LA_0RA0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LD_0LG0LD_1RE1LA_1RF1RA_0LA0RE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_23 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RE0LD_---0RE_1LF0LB_0LG1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_1LE0RD_---0LE_1RF0RB_0RG1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1727_24 : ~halts (TM_from_str "1RB1RC_1LA1LB_0RG1RD_1LE0RA_1LF1LF_0LA0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RB_0LG1LD_1RE0LA_1RF1RF_0RA0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
