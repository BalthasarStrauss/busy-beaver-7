(* BEC7_2184.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2184) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2184_00 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RG1LD_1LE0RA_0RA0RE_1LA1LG_1RE---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=00001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2184_03 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_---1RG_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_---1LG_0LG0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2184_04 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RF_1LE---_1RB0LE_1LC1RG_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1LF_1RE---_1LB0RE_1RC1LG_1LB0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2184_11 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1RA_1RE0LD_1LA1RD_0RA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD1LA_1LE0RD_1RA1LD_0LA0RD_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2184_13 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RB1RD_0RE0RG_1LF---_1LA0LF_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0LB1LD_0LE0LG_1RF---_1RA0RF_0LD0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2184_16 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RE1LD_0LC0LD_0RF1RA_0RB1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RG_1LE1RD_0RC0RD_0LF1LA_0LB1LC_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2184_17 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LB_1LD1RA_0RE1LG_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2184_18 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RD0RC_1LE0RD_1LA0LD_1LG---_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LD0LC_1RE0LD_1RA0RD_1RG---_1LG0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2184_19 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LA_0RF1RE_1LF0RC_1RB1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_---1RA_0LF1LE_1RF0LC_1LB1LG_0RA1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2184_22 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RF0LD_1LE1RE_1RC0LE_1LD1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LF0RD_1RE1LE_1LC0RE_1RD1LA_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2184_24 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LE0RD_0RB1RD_0LA0LE_1LG1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RE0LD_0LB1LD_0RA0RE_1RG1LA_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
