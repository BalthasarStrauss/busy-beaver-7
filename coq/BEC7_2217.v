(* BEC7_2217.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2217) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2217_01 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1LD_1LE0LF_0LF1RG_1LG0LA_1RB1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2217_02 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1LD_1LE0LG_1LF1LC_1RG1RE_0LD1RB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2217_03 : ~halts (TM_from_str "1RB---_0LC0RB_0RD0LD_1LE0LA_0LF1LG_1RA1LE_1LD0RE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2217_04 : ~halts (TM_from_str "1RB---_0LC0RB_0RD0LD_1LE0LA_0LF1LG_1RA1LE_1LD1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2217_05 : ~halts (TM_from_str "1RB---_0LC0RB_0RD0LD_1LE0LA_0LF1LG_1RA1LE_1RE1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2217_06 : ~halts (TM_from_str "1RB---_0LC0RB_0RF0LD_1RA1LE_0LD1LG_1LE0LA_1LF0RE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2217_07 : ~halts (TM_from_str "1RB---_0LC0RB_0RF0LD_1RA1LE_0LD1LG_1LE0LA_1LF1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F B [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2217_08 : ~halts (TM_from_str "1RB---_0LC0RB_0RF0LD_1RA1LE_0LD1LG_1LE0LA_1RE1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2217_09 : ~halts (TM_from_str "1RB---_0LC0RB_0RG1LD_1LE0LB_0LF1LD_1LG1RF_1RB0LA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2217_10 : ~halts (TM_from_str "1RB---_0LC0RB_0RG1LD_1LE0LF_0LF0LG_1LG0LA_1RB1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2217_11 : ~halts (TM_from_str "1RB---_0LC0RB_0RG1LD_1LE0LF_0LF1RG_1LG0LA_1RB1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2217_12 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE1RF_0RB0LG_0RE1LC_1LB1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2217_13 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE1RF_1RA0LG_0RE1LC_1LB1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2217_14 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE1RF_1RA0LG_1LB1LC_1LB0LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2217_15 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LB0LE_1LF1LA_1LG1RF_0RE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2217_20 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LE0RC_0RF1LF_1LG0LF_1RB1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2217_21 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1RD_1LE1RF_0RC1LD_0RG0LE_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LA1LD_1RE1LF_0LC1RD_0LG0RE_0LC0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2217_22 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1RD_1LE1RF_0RC1LD_1RG0LE_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LA1LD_1RE1LF_0LC1RD_1LG0RE_1LE1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [0] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2217_23 : ~halts (TM_from_str "1RB---_0LC0RB_1RD0RD_1LE---_0LC0LF_1RA0LG_1LD0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
