(* CTL7D_100.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 100) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_0LF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_0LF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_0LF1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_0LF1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_0RG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_0LG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_0RG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_0LG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_0RG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_0LG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_0RG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_0LG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RD0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RE0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_100_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
