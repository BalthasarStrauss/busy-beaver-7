(* CTL7D_969.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 969) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_00 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RD_1RB0LE_1LA1LF_0RG---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LD_1LB0RE_1RA1RF_0LG---_0RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD1RF_1LF1RE_1RD---_1LG0RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD1LF_1RF1LE_1LD---_1RG0LG_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RE_1RF1LC_0RB0LE_1RA0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LE_1LF1RC_0LB0RE_1LA0LA_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_03 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0RF_1LE---_0RC1LE_1RA0RA_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0LF_1RE---_0LC1RE_1LA0LA_1RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_04 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0RF_1LE1RA_0LF1LF_0LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD0LF_1RE1LA_0RF1RF_0RA0RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_969_05 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD1RA_1LA0LB_0RF---_1RG1LB_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD1LA_1RA0RB_0LF---_1LG1RB_1RC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_06 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD---_1LE1LD_0RB1LA_1RA1RE_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD---_1RE1RD_0LB1RA_1LA1LE_1LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_07 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD0LF_1LE---_1LF0LE_1RA0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LF_0RD0RF_1RE---_1RF0RE_1LA0RG_1RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_08 : ~halts (TM_from_str "1RB0RA_1LC0LB_1RD1LB_1LC1RE_0RF1RA_1RC1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_1LD1RB_1RC1LE_0LF1LA_1LC1LG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_1RA1RE_0LE1RF_0RC---_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1LD0RB_1LA1LE_0RE1LF_0LC---_1RB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_10 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LG0RD_1LF1RE_1RF0RA_0LC---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1RG0LD_1RF1LE_1LF0LA_0RC---_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_969_11 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LD1LB_1RA0LB_1LG0RF_1LD0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0RD1RB_1LA0RB_1RG0LF_1RD0LD_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA1LD_1RE1RF_1LB0LF_---1LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA1RD_1LE1LF_1RB0RF_---1RG_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_969_13 : ~halts (TM_from_str "1RB0RA_1LC1RC_0LG0LD_1LE0LD_0LF---_1LB1RA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_0RG0RD_1RE0RD_0RF---_1RB1LA_1RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_14 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LD_0LE0LC_1RE0LB_0RB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RD_0RE0RC_1LE0RB_0LB1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_15 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD0RF_1LB0LE_0LG1LC_1RC0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RA_1RD0LF_1RB0RE_0RG1RC_1LC0RD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_969_16 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RA_1LG1RE_0RF---_0RC1RD_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1LA_1RG1LE_0LF---_0LC1LD_0RF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_17 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD---_1RA0LE_1LF0LB_0LD1RE_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1RD---_1LA0RE_1RF0RB_0RD1LE_1RD0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_18 : ~halts (TM_from_str "1RB0RB_0LC1RC_0RG1RD_1LE---_0LG0LF_1LB1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LC_0LG1LD_1RE---_0RG0RF_1RB1RE_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_19 : ~halts (TM_from_str "1RB0RB_0RC0RF_1RD---_1RE1LB_1LF1LA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1LD---_1LE1RB_1RF1RA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_20 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD1RE_1LB0LD_0RA1RF_1LG0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD1LE_1RB0RD_0LA1LF_1RG0RF_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_21 : ~halts (TM_from_str "1RB0RB_0RC1RA_0LD0LE_1RE---_1LF1LC_1LG0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_0RD0RE_1LE---_1RF1RC_1RG0RE_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_22 : ~halts (TM_from_str "1RB0RB_1LB0RC_1RF0LD_1LE0LG_1LF0LA_1RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0LC_1LF0RD_1RE0RG_1RF0RA_1LA0RD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_23 : ~halts (TM_from_str "1RB0RB_1LC---_0RG0LD_1LE0LA_0LF0RF_1RG1RB_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_0LG0RD_1RE0RA_0RF0LF_1LG1LB_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_969_24 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LA1LA_0LE1RE_0RF0LG_1LC1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RA1RA_0RE1LE_0LF0RG_1RC1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
