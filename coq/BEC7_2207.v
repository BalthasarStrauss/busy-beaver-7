(* BEC7_2207.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2207) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2207_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RA_0LF1RE_1LF0LD_1LA0LE_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2207_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LC0LD_0RE1LD_0LF1RA_1LE---_1LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2207_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LC0LD_1LF1LE_0RF0LF_---1RA_1LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2207_04 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD0LF_0RE0RB_1LB0LC_---0LA_1LA0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2207_06 : ~halts (TM_from_str "1RB1LG_1RC1RA_1RD0LE_1LE1RG_1RB1LF_1LE0LE_---0RB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E A [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2207_07 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LB0LB_1RF1LE_1LD0LD_0LA0RF_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2207_09 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD1LB_0LE---_0LA1LE_1RE0RF_1LD1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2207_10 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RA_1LE0LD_0LF1LD_0RG1RF_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LA_1RE0RD_0RF1RD_0LG1LF_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2207_12 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RD_1LE1LG_0RA1LF_0LG0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LD_1RE1RG_0LA1RF_0RG0RF_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2207_13 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LD1LB_1RD0RE_1RA0RF_1RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RB_1RD1RB_1LD0LE_1LA0LF_1LG1RD_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2207_14 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_1LG0RE_1LA1RF_1RE1LD_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2207_15 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_0LE0LG_0RF0LB_1RA0RA_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_0RE0RG_0LF0RB_1LA0LA_1RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2207_22 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_0LE0LD_0RA1LE_0RA1RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_---1RD_0RE0RD_0LA1RE_0LA1LG_1LA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2207_23 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_0RE0LD_0LA1LA_0RA1RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_---1RD_0LE0RD_0RA1RA_0LA1LG_1RA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2207_24 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LC1LD_0RA0LE_1RC0LE_1RG0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RC1RD_0LA0RE_1LC0RE_1LG0LF_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
