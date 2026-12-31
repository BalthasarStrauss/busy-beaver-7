(* BEC7_2241.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2241) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2241_00 : ~halts (TM_from_str "1RB---_1LC1RG_0RD1LB_0RE1RD_1RF0LA_1RB0RF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LD1RB_0LE1LD_1LF0RA_1LB0LF_1LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B B [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2241_01 : ~halts (TM_from_str "1RB---_1LC1RG_0RD1LB_0RE1RD_1RF0LF_1RB0RF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LD1RB_0LE1LD_1LF0RF_1LB0LF_1LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B B [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2241_02 : ~halts (TM_from_str "1RB---_1LC1RG_0RD1RC_1LE0RC_0LF0LE_0RA1RD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LD1LC_1RE0LC_0RF0RE_0LA1LD_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2241_03 : ~halts (TM_from_str "1RB---_1LC1RG_0RD1RC_1LE0RC_0LF0LE_0RA1RD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LD1LC_1RE0LC_0RF0RE_0LA1LD_0LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2241_04 : ~halts (TM_from_str "1RB---_1LC1RG_0RD1RC_1RE0LA_1LF1RA_1LG0LF_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LD1LC_1LE0RA_1RF1LA_1RG0RF_0LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 7%nat C G [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2241_05 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_1LE1LC_1LF1RE_1LA0LG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_1RE1RC_1RF1LE_1RA0RG_1LB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2241_06 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_1LE1LE_0RF1LC_1RE0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_1RE1RE_0LF1RC_1LE0LG_1LA1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2241_07 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_0LE0RF_1RC1RA_0RE1RD_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_0RE0LF_1LC1LA_0LE1LD_0RF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2241_08 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_0LE0RF_1RC1RA_0RE1RD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_0RE0LF_1LC1LA_0LE1LD_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2241_09 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_1RD0RE_0RA0RF_1LA1LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_1LD0LE_0LA0LF_1RA1RD_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2241_10 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_1RD0RE_0RA1RF_1RA0RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_1LD0LE_0LA1LF_1LA0LE_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2241_11 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_1RD0RE_0RA1RF_1RG0RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_1LD0LE_0LA1LF_1LG0LE_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2241_12 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_1RD0RE_0RG1RF_1RA0RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_1LD0LE_0LG1LF_1LA0LE_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2241_13 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_1RE0RF_0LB1LF_0RA1RD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_1LE0LF_0RB1RF_0LA1LD_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2241_14 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_1RE0RF_1RA0RF_0RG1RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_1LE0LF_1LA0LF_0LG1LE_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2241_15 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_1RE0RF_1RB0RF_0RA1RD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_1LE0LF_1LB0LF_0LA1LD_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2241_16 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_1RE0RF_1RB1LF_0RA1RD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_1LE0LF_1LB1RF_0LA1LD_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2241_17 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LB_1RE0RF_1RG0RF_0RA1RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1RB_1LE0LF_1LG0LF_0LA1LE_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2241_18 : ~halts (TM_from_str "1RB---_1LC1RG_1LG0LD_0RE0LC_1RE0RF_1RA0RF_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RG0RD_0LE0RC_1LE0LF_1LA0LF_1LB1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2241_19 : ~halts (TM_from_str "1RB---_1LC1RG_1RB0RD_1LA0LE_1LF0LD_1LC0LE_0RG0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D G [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2241_20 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LB_0LE0RD_1RC1LF_0LA1LG_0LC0LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2241_21 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LC_0RG1RE_1LF0RB_1LD0LF_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LD1RC_0LG1LE_1RF0LB_1RD0RF_0LA1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2241_22 : ~halts (TM_from_str "1RB---_1RC0LA_1LD1LE_1RG1LC_0LF0RD_0LB0LE_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2241_24 : ~halts (TM_from_str "1RB---_1RC0LB_0LD0RF_1RF1LE_1LB0RC_1RE0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_0RD0LF_1LF1RE_1RB0LC_1LE0LG_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
