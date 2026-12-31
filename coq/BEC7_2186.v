(* BEC7_2186.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2186) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2186_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_1RF0RE_1LA1RF_1RE0LB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_1LF0LE_1RA1LF_1LE0RB_1RC0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2186_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1RB0LD_0RA1RF_1RA0RC_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1LB0RD_0LA1LF_1LA0LC_0LF1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2186_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_1LB0LE_0LF1RE_1LD0RA_0RF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [1;1;1;1] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2186_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_---1LD_0RE0RA_1LF1RE_0LA0LD_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_---1RD_0LE0LA_1RF1LE_0RA0RD_0RC1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2186_09 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RF_0LE1RA_0LA1LE_1RG0RF_0LA0RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2186_10 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD0RE_1LE0RC_1LF0LB_0LA1LF_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2186_14 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0RA_1LE---_0LE1LF_0RF0LA_1RF1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=11 *)
Lemma bec7_2186_16 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD1RE_1LB0LD_0RE0LA_1LD0LE_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D E [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2186_19 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1LF_0LE0LD_1RF---_1RA1LG_1RB1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2186_22 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_1RE---_1RA1LF_1LE1LB_0LC0RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2186_23 : ~halts (TM_from_str "1RB0RA_0LC0RA_---1LD_1LE0LG_0LF1LC_1RF1RA_0LD1RD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2186_24 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LA1LD_1LE---_0LF0RC_1RA0LG_0LD0LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
