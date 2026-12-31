(* BEC7_2208.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2208) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2208_01 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE1LD_0LB0LD_---0RC_0RG0RA_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE1RD_0RB0RD_---0LC_0LG0LA_1LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2208_12 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RD1RC_1LE1RA_1LF0RB_---0LG_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_0LD1LC_1RE1LA_1RF0LB_---0RG_1LC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2208_13 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RE0LD_1LB0LC_1LG0RF_1RB1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1LE0RD_1RB0RC_1RG0LF_1LB1LC_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2208_15 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RB1LD_1LC0LD_1RA0RF_0RG0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0LB1RD_1RC0RD_1LA0LF_0LG0LE_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2208_16 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RE_---1LE_0LG1RF_1LA0LD_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LE_---1RE_0RG1LF_1RA0RD_1LA1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C E [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2208_17 : ~halts (TM_from_str "1RB1RB_1RC0RG_0RD1RA_1LE0LG_1LF---_1RC0LF_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_0LD1LA_1RE0RG_1RF---_1LC0RF_0LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2208_20 : ~halts (TM_from_str "1RB1RC_0LC---_1RF0LD_0LE1RE_1LF1LC_1LG0RA_0RE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [0] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=001 *)
Lemma bec7_2208_22 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RA_1LE1LC_1RF0LC_0LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LA_1RE1RC_1LF0RC_0RD1LG_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A D [0] [1] [0;1;1] [0;0;1] [0;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2208_24 : ~halts (TM_from_str "1RB1RC_0RC0RB_0RD1RC_1LE1RA_1LF---_0LD0LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LB_0LD1LC_1RE1LA_1RF---_0RD0RG_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
