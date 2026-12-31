(* BEC7_2165.v — 23 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2165) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2165_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_0LE0LD_1RF0LF_0RB1LF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_0RE0RD_1LF0RF_0LB1RF_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2165_11 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1RA_1LA0LD_1RF---_1LF0RC_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1LA_1RA0RD_1LF---_1RF0LC_1LF1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2165_13 : ~halts (TM_from_str "1RB0RE_0RC1RD_0LD1LF_1LE0RG_1RA0LE_0LC0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_0RD1RF_1RE0LG_1LA0RE_0RC0RD_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D E [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=100 *)
Lemma bec7_2165_17 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_1RC1LA_1LG1RF_1RC---_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE0RD_1LC1RA_1RG1LF_1LC---_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E G [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)
