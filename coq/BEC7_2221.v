(* BEC7_2221.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2221) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2221_00 : ~halts (TM_from_str "1RB---_0LC1LC_1LD0LB_1RE0LE_1RA0RF_0RG1RF_1RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2221_03 : ~halts (TM_from_str "1RB---_0LC1LD_1RD0LC_1RE1LF_0LB0RG_1LB0LC_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2221_05 : ~halts (TM_from_str "1RB---_0LC1LE_0LD1LC_1RA0LE_1LG1RF_0LD0RF_0LA1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2221_07 : ~halts (TM_from_str "1RB---_0LC1LE_1RE0RD_0LB0RG_1RD1LF_1LB0LC_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2221_13 : ~halts (TM_from_str "1RB---_0LC1LF_1LE1RD_1RC1LG_1LD0LB_1LA1LE_0RF0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2221_14 : ~halts (TM_from_str "1RB---_0LC1LF_1LE1RD_1RC1LG_1LD0LB_1LA1LE_1LD0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G D [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2221_15 : ~halts (TM_from_str "1RB---_0LC1LF_1LE1RD_1RC1LG_1LG0LB_1LA1LE_1LD0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2221_16 : ~halts (TM_from_str "1RB---_0LC1LF_1RD0LC_1RE0RB_0LB0RG_1LB1LC_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat B G [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2221_17 : ~halts (TM_from_str "1RB---_0LC1LG_0LE1LD_1LB1LC_1RF0RB_1RB0RF_1LA1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2221_23 : ~halts (TM_from_str "1RB---_0LC1RA_0LB0RD_0LE0RG_1RF1LE_1LE1RD_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_0RB0LD_0RE0LG_1LF1RE_1RE1LD_1RC1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G B [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2221_24 : ~halts (TM_from_str "1RB---_0LC1RA_0LB0RD_1LE0RG_1LF1RD_1RE1LF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_0RB0LD_1RE0LG_1RF1LD_1LE1RF_1RC1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G B [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.
