(* BEC7_2198.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2198) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2198_00 : ~halts (TM_from_str "1RB1LA_0RC1RD_1RD---_1RE1LF_0LA0RE_1LD0LG_0RG0LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2198_01 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RD1LB_0RE0RD_1RA1RE_1LG1LB_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2198_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1RC0LE_0RC0LF_1LC1LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2198_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RG_0RE0LA_1LF1RF_0LG---_0RE0RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2198_09 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RB_0LA---_0RG0LF_0LA0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2198_10 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA0RC_0RE0LF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2198_12 : ~halts (TM_from_str "1RB1LB_0LC1LC_1RD0LC_1RE1RA_1LF0RE_1RD1LG_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E E [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2198_14 : ~halts (TM_from_str "1RB1LB_1LA0LC_1LF1RD_0RE0LA_1LB1RE_---1LG_0LD1LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B E [1] [1] [1;1] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2198_15 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1RA0LE_0LG0LF_0RC0RA_0LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2198_16 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1RA0LE_1LF0RE_1LG---_1RC0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2198_18 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LG1LD_1LE0LD_1LF0LC_0LB1RA_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2198_19 : ~halts (TM_from_str "1RB1LB_1LC1RD_1RE0RD_1LA0LB_---1RF_1RG0RF_0LD0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2198_20 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RG1RE_1RG0RF_---1LG_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LG1LE_1LG0LF_---1RG_1LC1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2198_22 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0RE1LE_1LF0LE_0RA1LG_0RD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2198_23 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0RE1LE_1LF0LE_1RC0LG_0RA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2198_24 : ~halts (TM_from_str "1RB1LB_1RC1LD_0RD0RF_1LE0LG_0LA1LE_1LE0RF_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
