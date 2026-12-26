(* CTL7D_1352.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1352) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_00 : ~halts (TM_from_str "1RB1RA_1LC0RD_---0LD_1RA1LE_0LF0LB_1LA1LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_---0RD_1LA1RE_0RF0RB_1RA1RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_01 : ~halts (TM_from_str "1RB1RA_1LC0RD_---1LD_1LE0RG_1LF0RC_0RA0LD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_---1RD_1RE0LG_1RF0LC_0LA0RD_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_02 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LD0LC_0RE0LB_1RF1RG_0RA0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RD0RC_0LE0RB_1LF1LG_0LA0LD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_03 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LD0LC_0RE0LB_1RF1RG_0RA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RD0RC_0LE0RB_1LF1LG_0LA0LD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_04 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LD0LC_0RE0LG_1RF1LF_0RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RD0RC_0LE0RG_1LF1RF_0LA0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_05 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LD1LC_0LE1LC_1RF1LG_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RD1RC_0RE1RC_1LF1RG_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_06 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LD1LC_1LE1LC_1LF0RA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RD1RC_1RE1RC_1RF0LA_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_07 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LD1LD_1LE1LC_0RF0RD_---1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RD1RD_1RE1RC_0LF0LD_---1LG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_08 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LG1LD_1LE0RF_1LF---_1RA0LB_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RG1RD_1RE0LF_1RF---_1LA0RB_1LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1352_09 : ~halts (TM_from_str "1RB1RA_1LC0RD_0RG0LD_0LE0LC_1RF1RA_0RG---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0LG0RD_0RE0RC_1LF1LA_0LG---_1LB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_10 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA0LC_0RE0LC_0RB0RF_0LB0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA0RC_0LE0RC_0LB0LF_0RB0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_11 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LD1LB_1RA0LE_1LC0LF_---1LG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RD1RB_1LA0RE_1RC0RF_---1RG_0RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1352_12 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LD1LB_1RA1LE_0LC0LF_---1LG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RD1RB_1LA1RE_0RC0RF_---1RG_1LF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_13 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LE1LD_1LC0RE_1LF0LB_0RA0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RE1RD_1RC0LE_1RF0RB_0LA0RG_---1RB") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_14 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LF1LD_0LE0LC_0RA0LG_0RA1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RF1RD_0RE0RC_0LA0RG_0LA1RC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_15 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LF1LD_0LE0LC_0RA1LG_0RE1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RF1RD_0RE0RC_0LA1RG_0LE1RC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_16 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LF1LD_0LE0RG_0RC---_1LG1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RF1RD_0RE0LG_0LC---_1RG1RG_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1352_17 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LF1LD_0LE0RG_1RC---_1RG1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RF1RD_0RE0LG_1LC---_1LG1RG_1LA0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_18 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LG1LD_0LE0LC_0RF0LF_0LG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RG1RD_0RE0RC_0LF0RF_0RG---_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_19 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LG1LD_0LE0LC_0RF1LF_0LG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RG1RD_0RE0RC_0LF1RF_0RG---_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_20 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LG1LD_1LE0RF_1LF---_1RA0LB_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RG1RD_1RE0LF_1RF---_1LA0RB_1LF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_21 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RA0LB_1LB1RE_---0RF_0RG1LB_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1LA0RB_1RB1LE_---0LF_0LG1RB_0RB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_22 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RD0LC_1RE0RG_0LG1RF_1RA---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1LD0RC_1LE0LG_0RG1LF_1LA---_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_23 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RD0LC_1RE0RG_0LG1RF_1RG---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1LD0RC_1LE0LG_0RG1LF_1LG---_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1352_24 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RE1LD_1RC0LD_0RA0LF_---1LG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1LE1RD_1LC0RD_0LA0RF_---1RG_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
