(* CTL7D_121.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 121) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_00 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_01 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_02 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_04 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_05 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_06 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_07 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_08 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_09 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_10 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_11 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_13 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1RF0RA_1RG1RD_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB0RD_1LE1RC_1LF0LA_1LG1LD_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_14 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RF_1LE---_0RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LF_1RE---_0LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_15 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RF_1LE---_1RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LF_1RE---_1LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_16 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LA0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RA0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_17 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LA0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RA0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_121_18 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LA0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RA0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_121_19 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LA0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RA0LF_0LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_20 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LA0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RA0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_121_21 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LA0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RA0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_121_22 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LA0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RA0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_121_23 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LB0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RB0LF_0RD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_121_24 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LB0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RB0LF_0LE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
