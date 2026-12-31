(* BEC7_2163.v — 15 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2163) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2163_02 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LC_1LE1LG_1RF---_0RD0RA_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RC_1RE1RG_1LF---_0LD0LA_1RD1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=001 *)
Lemma bec7_2163_04 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD1RA_1LE0RD_0LF---_1LA1LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_0RD1LA_1RE0LD_0RF---_1RA1RG_0LB0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [1;0;1] [0;0;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)
