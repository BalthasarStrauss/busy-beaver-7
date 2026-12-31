(* BEC7_2200.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2200) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2200_01 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0LE_0LG0LC_1RA1LE_0RB1LG_---0RB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E F [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2200_02 : ~halts (TM_from_str "1RB1LD_0LC0RB_0RD0LD_1LE0RG_0LF0RA_1RA1LA_---1LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2200_03 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_1LF0LE_1RA0LA_1LG0LA_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2200_04 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_1RB0LE_1RD0LF_1LB0LG_1LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2200_05 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LD_1RE1LD_---1LF_1LG0LG_1RA0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2200_08 : ~halts (TM_from_str "1RB1LD_0RC0LB_0LD---_0RE1RD_1LF0RA_1LG1RA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0RD---_0LE1LD_1RF0LA_1RG1LA_0LF0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=00001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=00001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_2200_11 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_---0RF_1RG1RD_0LC1LE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2200_14 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0LG_1LA0RC_0RF1LF_0LC0RB_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A E [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2200_15 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD---_1LE1RB_1LF0LE_0RG1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD---_1RE1LB_1RF0RE_0LG1RG_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2200_20 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LA0LB_0LE1LA_1RF---_1RG0RF_1RB0RF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=1010 *)
Lemma bec7_2200_22 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LE0RA_1LB0RC_1LF1LG_1RC1LA_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 7%nat C B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2200_23 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LE0RA_1LC0LF_1RA1LA_0LG0RE_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2200_24 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RF1RA_0RG0LE_1LB0LD_0LC0RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1LF1LA_0LG0RE_1RB0RD_0RC0LA_---1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
