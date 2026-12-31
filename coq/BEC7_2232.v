(* BEC7_2232.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2232) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2232_04 : ~halts (TM_from_str "1RB---_1LC0LC_0RD1RC_1LE0RG_1LE0LF_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LD1LC_1RE0LG_1RE0RF_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2232_06 : ~halts (TM_from_str "1RB---_1LC0LC_1RA1LD_1RE0LD_0RF1RB_0RG0LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1LA1RD_1LE0RD_0LF1LB_0LG0RD_1RA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2232_09 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_0LG0RE_0RG1RF_1RE1LD_1LA1LA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2232_10 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_0LG0RE_0RG1RF_1RE1LD_1RD1LA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2232_14 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LA_1LF0LC_0RE0RF_0LG0LA_0RD1LG") c0.
Proof. solve_becpos7_vm 5000%N 1%nat C E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2232_18 : ~halts (TM_from_str "1RB---_1LC0LF_1RD1LB_1RG0RE_1RC1LF_0RD0LA_1LC0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2232_20 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_1RF1RE_1RD1LC_0RG1RA_1LA1LB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E E [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2232_21 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_1RF1RE_1RD1LC_1LB1RA_1LA1LB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E E [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2232_24 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_1RA1RE_1RC0LF_1RE0RF_0LF0LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
