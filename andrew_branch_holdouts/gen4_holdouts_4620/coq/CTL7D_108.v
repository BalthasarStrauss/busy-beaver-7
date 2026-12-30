(* CTL7D_108.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 108) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RB0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RB1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RC0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RC0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RC0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RC1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RD0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RD0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RD0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RD1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RF0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RF0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RF0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0RF1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
