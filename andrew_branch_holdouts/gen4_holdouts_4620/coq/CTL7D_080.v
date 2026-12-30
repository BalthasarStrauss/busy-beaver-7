(* CTL7D_080.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 80) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RC0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RD0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RE0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RF0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RF1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RF1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RG0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0LG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0RG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0LA0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0LA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0LA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0LA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0LB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0LB0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_0LB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
