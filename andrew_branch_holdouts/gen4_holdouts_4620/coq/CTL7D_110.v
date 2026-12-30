(* CTL7D_110.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 110) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LC0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LC0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LC0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LC1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LD0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LD0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LD0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LD0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LD0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LD1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LD1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LF0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LF0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LF0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LF1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LF1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF---_1RA0LF_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LG0LD_1RE0LB_1RF---_1LA0RF_0LF1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
