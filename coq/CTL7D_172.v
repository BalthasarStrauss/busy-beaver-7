(* CTL7D_172.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 172) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_00 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LD_1LE0RG_1RA0LC_1LD0RE_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0LD0RD_1RE0LG_1LA0RC_1RD0LE_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_01 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LA_0RC0LE_1LC1LF_1RG1LD_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RA_0LC0RE_1RC1RF_1LG1RD_0LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_02 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LE_1LF0LC_0LD0RD_0RA0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RE_1RF0RC_0RD0LD_0LA0LG_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_03 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD1LD_1LE0LC_1RA0LD_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD1RD_1RE0RC_1LA0RD_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_04 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD0RF_1LE1LD_0RA1RB_0LG1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD0LF_1RE1RD_0LA1LB_0RG1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_05 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD0RF_1LE1LD_0RF0RG_---1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD0LF_1RE1RD_0LF0LG_---1LG_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_06 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD0RG_1LE1LD_0RA1RB_0RA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD0LG_1RE1RD_0LA1LB_0LA1LF_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_07 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD0RG_1LE1LD_0RA1RB_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD0LG_1RE1RD_0LA1LB_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_08 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD0RG_1LE1LD_0RF1RB_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD0LG_1RE1RD_0LF1LB_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_09 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LC0LD_1RE1LA_0RA0RD_0RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RC0RD_1LE1RA_0LA0LD_0LG0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_10 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LC0LD_1RE1LA_0RA1LE_0RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RC0RD_1LE1RA_0LA1RE_0LG0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_11 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD0LD_1LE1LD_1RA1RB_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD0RD_1RE1RD_1LA1LB_---0LG_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_12 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1LG_1LE1LD_1RA1RB_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1RG_1RE1RD_1LA1LB_---0LG_0LE1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_13 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RA_1RC0LE_1LC0LE_1RG---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LA_1LC0RE_1RC0RE_1LG---_1RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_14 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RG_1LE1LD_1RA1RB_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LG_1RE1RD_1LA1LB_---0LG_0LE1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_15 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD1LE_1RF0LC_0LD0LA_0RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1RD1RE_1LF0RC_0RD0RA_0LA1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_16 : ~halts (TM_from_str "1RB1RF_1RC0LD_0RD---_0LE0LC_1LE0LF_1RG1LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_0LD---_0RE0RC_1RE0RF_1LG1RF_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_17 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RG_1LE1LD_0RF1LA_0RA1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1LG_1RE1RD_0LF1RA_0LA1RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_18 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RG_1LE1LD_0RF1LA_1LC1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1LG_1RE1RD_0LF1RA_1RC1RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_19 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0LA_1LB1LE_0RB0LF_1RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD0RA_1RB1RE_0LB0RF_1LE0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_20 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RA_1LE---_1LF0LC_1RG1LB_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LA_1RE---_1RF0RC_1LG1RB_0RE1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_21 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1LD_1LE0LC_1RA0LD_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD1RD_1RE0RC_1LA0RD_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_22 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1LC_1LE0RC_1RB1LD_0RG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_0RD1RC_1RE0LC_1LB1RD_0LG0RC_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_23 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LE_1RB0LC_1LC1LG_0LB---_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RE_1LB0RC_1RC1RG_0RB---_1LD0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_172_24 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0LG_0RE1LA_1LC1RA_---1LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1LD0RG_0LE1RA_1RC1LA_---1RG_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
