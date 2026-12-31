(* BEC7_2182.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2182) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2182_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD1RG_1LA0RD_0RF0LA_1RC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD1LG_1RA0LD_0LF0RA_1LC0LA_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2182_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RC_1LA0RC_0LF0LE_0RG1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LC_1RA0LC_0RF0RE_0LG1LA_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=01 *)
Lemma bec7_2182_05 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD---_1LE1RC_1LF0LE_0RF1RB_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_0LD---_1RE1LC_1RF0RE_0LF1LB_1RA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2182_07 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LC1RD_0RB1LA_1RF1LE_0RF0LA_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 1%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2182_10 : ~halts (TM_from_str "1RB0LE_1LC0LA_1RF0LD_0RE1LB_1LB---_0LG0RF_1RC1RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2182_11 : ~halts (TM_from_str "1RB0LE_1LC0LB_1LD1LB_0RE0RF_0RG1RF_1RA1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RB_1RD1RB_0LE0LF_0LG1LF_1LA1LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2182_14 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1LB_1LB1RA_1LG0RF_1RA---_0LF0LC") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C A [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2182_15 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0RC_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0LC_1LF1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2182_16 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_1RG1RF_1RA0RC_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_1LG1LF_1LA0LC_1RB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2182_21 : ~halts (TM_from_str "1RB0LE_1LC0RG_---0LD_0LE0LA_1LF0RC_1RB1LE_1RF0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2182_22 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LA0LD_1LB0LC_0RF0RE_1RB0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1RA0RD_1RB0RC_0LF0LE_1LB0LG_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2182_24 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0RE_1LE0RG_0LF0LA_0RA1RD_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0LE_1RE0LG_0RF0RA_0LA1LD_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
