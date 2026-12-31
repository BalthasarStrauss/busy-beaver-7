(* BEC7_2247.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2247) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2247_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_1LB0LE_1LC0LE_0LA0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_1RB0RE_1RC0RE_0RA0LB_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2247_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_1LB0LE_1LC0LE_0LA0RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_1RB0RE_1RC0RE_0RA0LG_1LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2247_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0RG0LE_1LC0LF_0LG0LF_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0LG0RE_1RC0RF_0RG0RF_0LB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2247_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0RG0LE_1LC1LF_0LE1RD_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0LG0RE_1RC1RF_0RE1LD_0LB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2247_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_1LG0LE_1LC0LF_0LG0LF_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_1RG0RE_1RC0RF_0RG0RF_0LB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2247_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_1LG0LE_1LC0LF_1RC0LF_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_1RG0RE_1RC0RF_1LC0RF_0LB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2247_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_1LG0LE_1LC1LF_0LE1RD_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_1RG0RE_1RC1RF_0RE1LD_0LB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2247_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LF0LE_1LC0LE_1RC0RF_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1RF0RE_1RC0RE_1LC0LF_0RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2247_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RD_1LE1RC_0RG0LF_0LD0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LD_1RE1LC_0LG0RF_0RD0RE_0LA1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2247_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_0RF1LC_1RC0LD_0RB1RF_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LE_0LF1RC_1LC0RD_0LB1LF_0LE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C C [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2247_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_0RF1LC_1RC0LD_0RB1RF_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LE_0LF1RC_1LC0RD_0LB1LF_1LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C C [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2247_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0RE0LD_1LC0LF_1RA1LB_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_0LE0RD_1RC0RF_1LA1RB_0LC0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2247_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0RE0LD_1LC0LF_1RA1LB_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_0LE0RD_1RC0RF_1LA1RB_0LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2247_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0RE0LD_1LC1LF_1RC0LG_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_0LE0RD_1RC1RF_1LC0RG_0LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2247_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RG_0RE0LD_1RF1LA_0LG0RD_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LG_0LE0RD_1LF1RA_0RG0LD_1LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2247_17 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LE_0LE1LD_1RA1LF_0LA0LB_1LD0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2247_18 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LE_0LE1LD_1RA1LF_0LA1LC_1LD0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2247_19 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LE_1LE1RC_0RF1LD_0RB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RE_1RE1LC_0LF1RD_0LB1LF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2247_20 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RA_1LE1RA_1LE0LF_1LB0LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LA_1RE1LA_1RE0RF_1RB0RE_0LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
