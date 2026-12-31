(* BEC7_2246.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2246) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2246_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_1LF0LE_1LC0LE_1RC1RA_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LG_1RF0RE_1RC0RE_1LC1LA_0RA0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2246_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RA_1LE0LD_1RB1LC_0RC1RG_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LA_1RE0RD_1LB1RC_0LC1LG_1RF0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2246_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RE_1RB1LC_1RA0LD_1RG1RG_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LE_1LB1RC_1LA0RD_1LG1LG_1LB0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C C [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2246_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RF_1LE0LD_1LA0RG_1RB0RE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LF_1RE0RD_1RA0LG_1LB0LE_0LF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2246_05 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LE_0LE0RD_0LF1LE_1RA1LC_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2246_07 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LF_0LB0LE_1RA1LC_0LE1LF_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2246_08 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LF_0LF0LE_1RA1LC_0LE1LF_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2246_09 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LF_1LF1RE_1LD1RD_0RG0LC_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RF_1RF1LE_1RD1LD_0LG0RC_0LA1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2246_10 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LF_1LF1RE_1RD---_0RG0LC_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RF_1RF1LE_1LD---_0LG0RC_0LA1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2246_11 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RB_0RB1LE_1LF0LC_1LG0LD_0LA1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2246_12 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RB_1RC1LE_1LD0LF_1LA0LE_0LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E G [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2246_13 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RC_1RB1RE_1LF0LE_0RF1LD_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LC_1LB1LE_1RF0RE_0LF1RD_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2246_14 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1RB_1LB1RE_1LF1RD_0LF0LD_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD1LB_1RB1LE_1RF1LD_0RF0RD_1LA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2246_18 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RG_1LE0LG_1LF0RE_1RD0LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LG_1RE0RG_1RF0LE_1LD0RC_0RF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C C [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2246_19 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RG_1LE1RB_1LF0RE_1RD0LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LG_1RE1LB_1RF0LE_1LD0RC_0RF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C C [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2246_24 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_0RE0LD_1LC1LB_0LA1RB_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_0LE0RD_1RC1RB_0RA1LB_0LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
