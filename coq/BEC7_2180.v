(* BEC7_2180.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2180) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2180_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE0LD_1LB0LA_0LG0RF_1RB1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1LE0RD_1RB0RA_0RG0LF_1LB1LC_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=100 *)
Lemma bec7_2180_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA0LD_1LE0RF_1LA0LC_1RD0RG_0RB---") c0.
Proof. solve_becpos7_vm 5000%N 7%nat A F [1] [0] [0;0;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2180_06 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0LD_0RE0LA_1RF0RB_0LG1RD_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_---0RD_0LE0RA_1LF0LB_0RG1LD_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2180_08 : ~halts (TM_from_str "1RB0LD_1LC1RG_---0LD_0RE0LA_1RF0RC_1RG1RD_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_---0RD_0LE0RA_1LF0LC_1LG1LD_1RA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2180_09 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0RA_1RE1LE_1RF0LF_0RF1LG_1RC0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2180_10 : ~halts (TM_from_str "1RB0LD_1RC0LB_0LA0RA_1RE1LE_1RF0LG_0RF1LB_0RF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B F [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=11010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=100 *)
Lemma bec7_2180_16 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RA_1LE1LC_1RF1RF_0RB1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1LA_1RE1RC_1LF1LF_0LB1LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C C [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=00100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2180_21 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0RE1LD_1RF0LC_1RA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LG_0LE1RD_1LF0RC_1LA0LD_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [1;1;1;1] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2180_23 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0RE0LA_1LD1RA_0RC---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LG_0LE0RA_1RD1LA_0LC---_0RB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2180_24 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD---_1LE0RD_0LB0RB_0RF1LG_1LE0LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
