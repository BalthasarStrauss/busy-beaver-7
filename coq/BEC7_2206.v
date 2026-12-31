(* BEC7_2206.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2206) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2206_00 : ~halts (TM_from_str "1RB1LG_0LC1RA_---1RD_1LE1RF_0RC1LD_0RG0LE_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LA_---1LD_1RE1LF_0LC1RD_0LG0RE_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2206_01 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD0RC_0LE1LA_1RF0RB_1RC---_1LD0LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2206_02 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RG_1LE0LA_1LF1LE_0LA---_1LA1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2206_03 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_0LE---_0LG1LF_1LG1LC_1RF0LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2206_04 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_0LE---_0LG1RF_1LG1LC_1RF0LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2206_08 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0RC_1RE---_1LF1RC_1RG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0LC_1LE---_1RF1LC_1LG1LF_1RA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=010 *)
Lemma bec7_2206_09 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD0RG_1RE0LA_---1RF_1RC0RF_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_1RD0LG_1LE0RA_---1LF_1LC0LF_1RD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat F G [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2206_10 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1LD_1LE0LD_0RF1RA_0LA1RG_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1RD_1RE0RD_0LF1LA_0RA1LG_1LC1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2206_11 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1LD_1LE0LD_0RF1RA_1RB1RG_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1RD_1RE0RD_0LF1LA_1LB1LG_1LC1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2206_12 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0LC_1RE1LC_1RF0RE_0RA1RE_0LG1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2206_13 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RD1LB_0LA0RE_0RA1RF_1RE1LD_1RB---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2206_15 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RC0LD_0LE1LB_1RF1LC_0RF1RA_0RF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2206_16 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RD0LC_1LB0LE_1RF0RE_1RG---_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0LD0RC_1RB0RE_1LF0LE_1LG---_1LA1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2206_17 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0RC_1LE0RD_1LA0LD_---0RB_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1LD0LC_1RE0LD_1RA0RD_---0LB_1LG0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B G [0] [1] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2206_18 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0LC_0RE0RD_1RF---_1LA0LB_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0RC_0LE0LD_1LF---_1RA0RB_0RF0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2206_19 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_0LE1RE_1LB1RF_1RE---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_0RE1LE_1RB1LF_1LE---_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2206_20 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RB0LD_1RA0LE_1LF0LF_1RG1LE_---0RB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E A [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2206_21 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RF1RD_1LF0LE_1RC0LE_1LA0RF_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D F [1] [0] [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2206_22 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD0LC_1RE1LF_0LD0RA_1LC0LA_0RE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2206_23 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RE_1RA0RC_1LF0LB_0LA1LF_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
