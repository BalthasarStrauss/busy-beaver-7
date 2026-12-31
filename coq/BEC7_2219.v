(* BEC7_2219.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2219) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2219_03 : ~halts (TM_from_str "1RB---_0LC0RE_1LF1LD_1RE1LA_1LD0RB_1LG1LB_0RC0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2219_04 : ~halts (TM_from_str "1RB---_0LC0RE_1LF1LD_1RE1LA_1LG0RB_1LG1LB_0RC0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2219_06 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0RD_1LB1RD_1LF0LF_0RG0LE_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1LE0LD_1RB1LD_1RF0RF_0LG0RE_0LD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2219_07 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0RD_1LE0LG_1RF1RA_1LD0RB_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1LE0LD_1RE0RG_1LF1LA_1RD0LB_1RF0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2219_08 : ~halts (TM_from_str "1RB---_0LC0RE_1RF0LD_0LE1LD_1RC0RF_0LD0RG_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2219_11 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RD_0RE0LD_1LA0LA_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD1LD_0LE0RD_1RA0RA_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2219_12 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RD_0RE0RG_0LF1LA_0LG0RA_1LC1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2219_13 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RD_1RE0LD_0RF0LC_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD1LD_1LE0RD_0LF0RC_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2219_16 : ~halts (TM_from_str "1RB---_0LC0RF_1LG1LD_0LE1RE_1RA1LC_1RD0RF_0LD1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2219_18 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LB_0RE1RG_1LC1RF_0RB0LA_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LD1RB_0LE1LG_1RC1LF_0LB0RA_1RC1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G B [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2219_19 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LB_1LE1RG_0RA0LE_1RC0RC_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LD1RB_1RE1LG_0LA0RE_1LC0LC_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=11011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)
Lemma bec7_2219_21 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_1LE0LD_1LC0RB_0RE1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LF0RD_1RE0RD_1RC0LB_0LE1LG_1LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2219_22 : ~halts (TM_from_str "1RB---_0LC0RF_1RG1LD_0LE1RE_1RA1LC_1RD0RF_0LD1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2219_23 : ~halts (TM_from_str "1RB---_0LC0RG_0LD0LC_1RE1LF_0RF0RB_1LD0LF_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2219_24 : ~halts (TM_from_str "1RB---_0LC0RG_0LD0LC_1RE1LF_1LF0RB_1LD0LF_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.
