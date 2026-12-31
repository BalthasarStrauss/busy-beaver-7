(* BEC7_2233.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2233) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2233_00 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_0LC1LB_0RE0LF_1RA1LA_1LC0RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=001 *)
Lemma bec7_2233_01 : ~halts (TM_from_str "1RB---_1LC0RA_1RD0LC_1RE1RG_0RF1RB_0LB0LG_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LD0RC_1LE1LG_0LF1LB_0RB0RG_0LB1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A C [0] [0] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2233_03 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA1LE_---1LF_0RF0LG_1RB0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2233_04 : ~halts (TM_from_str "1RB---_1LC0RB_0LE0LD_1LC0RG_1RA1LF_0LC1LD_1RE1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2233_05 : ~halts (TM_from_str "1RB---_1LC0RB_0LE0RD_0LC1LB_1RA1LF_1RE1LG_1RC0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2233_06 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1LB1LF_1RA1LC_1LC0LG_0LB0LA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2233_07 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1LB1LF_1RA1LC_1LC0LG_0LF0LA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2233_08 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1LB1LG_1RA0RF_0LB0LA_1LC0LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2233_09 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1LB1LG_1RA0RF_0LG0LA_1LC0LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2233_10 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1LB1LG_1RA0RF_0LG1LA_1LC0LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2233_11 : ~halts (TM_from_str "1RB---_1LC0RB_0LF0LD_1LE0RF_0LF0RG_1RA1LG_0LC1LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2233_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LF0LD_1LE1LG_0LF0RF_1RA1LD_1RE0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2233_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LF0RD_1LG1LE_1LC0LG_1RA1LD_1RF0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2233_15 : ~halts (TM_from_str "1RB---_1LC0RB_0RE1LD_1RB0LA_0LC0RF_1LF0LG_1RE1LG") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2233_16 : ~halts (TM_from_str "1RB---_1LC0RB_1RF1LD_0LE0RF_1LF0LD_1RG1LC_1RC1RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2233_17 : ~halts (TM_from_str "1RB---_1LC0RC_1LE1RD_1RC1LB_1LD0LF_0LA1LG_1LE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D D [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=1111 *)
Lemma bec7_2233_19 : ~halts (TM_from_str "1RB---_1LC0RD_0LD1LC_0LE0RD_1LF0RA_1RF1RG_1RA0LG") c0.
Proof. solve_becpos7_vm 5000%N 7%nat C D [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1000 *)
Lemma bec7_2233_23 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LD_1LE1RG_1LF0RE_1LA1LB_1RE0LG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat G E [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
