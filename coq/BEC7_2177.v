(* BEC7_2177.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2177) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2177_00 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LA1RD_---1RE_0RB1LC_1LA0RG_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LF_1RA1LD_---1LE_0LB1RC_1RA0LG_0LF0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2177_01 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1LB_1RA0RE_1LF0RD_1LA---_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1RB_1LA0LE_1RF0LD_1RA---_---1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A A [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2177_02 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_1LE1LD_1LA0RF_0LA0RA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_1RE1RD_1RA0LF_0RA0LA_0LF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2177_03 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0LA0RE_1RB0RF_1LC0LG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0RA0LE_1LB0LF_1RC0RG_0LD0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2177_05 : ~halts (TM_from_str "1RB0LA_1RC0RD_0LD0RF_0LA1LE_1LD1LA_1RG0RF_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D F [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2177_06 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RE_1LB1LA_0LB0RF_0RG0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LE_1RB1RA_0RB0LF_0LG0LE_1RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2177_07 : ~halts (TM_from_str "1RB0LA_1RC1LE_0LD0RF_0LA1LB_1LD0LA_1RG0RF_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2177_08 : ~halts (TM_from_str "1RB0LA_1RC1RB_0RD0RF_1LE0RE_1LE1LA_0RG1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_0LD0LF_1RE0LE_1RE1RA_0LG1LC_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2177_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LD0RF_0LA1LE_0LG1LC_0RE0RF_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2177_11 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RC_0RF1LE_---1LC_0LA1LG_0RG1LA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C C [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2177_12 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD1LB_0LA1LE_0LG1LC_0RE0RF_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2177_13 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1RC_1LE1RE_1LA0RF_0RE0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1LC_1RE1LE_1RA0LF_0LE0LE_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2177_14 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0LE_0RE1LA_---0RF_1RB0RC_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0RE_0LE1RA_---0LF_1LB0LC_1LF0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2177_15 : ~halts (TM_from_str "1RB0LB_0LB0RC_1LD1RE_1LA0RD_1RF0RG_0RG1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB0LC_1RD1LE_1RA0LD_1LF0LG_0LG1RB_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2177_17 : ~halts (TM_from_str "1RB0LB_0LC1LE_1LD0RC_0LE1LG_1RF1LD_1RC---_1RD1LA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2177_19 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE0RD_1RB1LB_1RD1LF_---1LG_0RD0LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2177_20 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD1LC_1RA1LF_1LC0RB_---1LG_0RG0LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2177_21 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_1RE1LF_1RA0LB_1LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_1LE1RF_1LA0RB_1RG---_0LA0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2177_23 : ~halts (TM_from_str "1RB0LB_1LC1RA_1LE1LD_0RA0LD_1RF0RE_1RG1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LA_1RE1RD_0LA0RD_1LF0LE_1LG1LE_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2177_24 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LE1LD_0RA0LD_1RF0RE_1LD1RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1RE1RD_0LA0RD_1LF0LE_1RD1LE_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
