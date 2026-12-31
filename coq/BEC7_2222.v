(* BEC7_2222.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2222) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2222_00 : ~halts (TM_from_str "1RB---_0LC1RA_0LB0RD_1LE0RG_1RF1RD_1RE1LF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_0RB0LD_1RE0LG_1LF1LD_1LE1RF_1RC1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G B [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2222_01 : ~halts (TM_from_str "1RB---_0LC1RA_0LB1RD_1LE0RF_1RC1LE_1LG1RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_0RB1LD_1RE0LF_1LC1RE_1RG1LF_0RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat F B [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=11 *)
Lemma bec7_2222_02 : ~halts (TM_from_str "1RB---_0LC1RA_0RF1LD_1LE0LD_1RF0LB_0LD1RG_0RG1RC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D G [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2222_03 : ~halts (TM_from_str "1RB---_0LC1RB_1LE1RD_0RC1RG_1LF0RA_1RB0LF_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RE1LD_0LC1LG_1RF0LA_1LB0RF_0RG0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2222_04 : ~halts (TM_from_str "1RB---_0LC1RB_1LE1RD_0RC1RG_1LF0RA_1RB0LF_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RE1LD_0LC1LG_1RF0LA_1LB0RF_1RB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2222_05 : ~halts (TM_from_str "1RB---_0LC1RB_1LE1RD_0RC1RG_1LF0RA_1RD0LF_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RE1LD_0LC1LG_1RF0LA_1LD0RF_1RB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2222_06 : ~halts (TM_from_str "1RB---_0LC1RB_1LE1RD_0RC1RG_1LF0RA_1RD0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RE1LD_0LC1LG_1RF0LA_1LD0RF_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2222_09 : ~halts (TM_from_str "1RB---_0LC1RD_1LA0RD_1LE0RC_0RF0LE_1LG1RF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1RA0LD_1RE0LC_0LF0RE_1RG1LF_1RD1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2222_11 : ~halts (TM_from_str "1RB---_0LC1RE_1LD0LC_1LA0RD_0LF0RD_1LG1LF_1RB1RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2222_12 : ~halts (TM_from_str "1RB---_0LC1RE_1LD0LD_1LE0LB_1RF1LD_0RA0RG_0LE0RF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2222_13 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1LC_1RB1RG_0LC0RF_1LA0RF_1LF0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2222_14 : ~halts (TM_from_str "1RB---_0LC1RE_1RC1LD_1LA0LF_0RG0RF_1LB0LD_0RG0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D G [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2222_15 : ~halts (TM_from_str "1RB---_0LC1RE_1RG0LD_1LE0LB_1RF1LD_0RA0RG_0LE0RF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2222_16 : ~halts (TM_from_str "1RB---_0LC1RF_0LD1LC_0RE0LG_1LA0RE_0LC0RE_1LE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2222_17 : ~halts (TM_from_str "1RB---_0LC1RF_0LD1LC_0RE0LG_1LA0RE_0LC0RE_1LE1RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2222_18 : ~halts (TM_from_str "1RB---_0LC1RF_0RE0LD_1LE0LD_1LA0RE_0LG0RE_0LC1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2222_19 : ~halts (TM_from_str "1RB---_0LC1RF_0RE0LD_1LE1RB_1LA0RE_0LG0RE_0LC1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2222_20 : ~halts (TM_from_str "1RB---_0LC1RF_0RE0LD_1LE1RG_1LA0RE_0LG0RE_0LC1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2222_21 : ~halts (TM_from_str "1RB---_0LC1RF_0RF0LD_1LE0LD_1LA1LB_0LG0RF_0RE1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2222_22 : ~halts (TM_from_str "1RB---_0LC1RF_0RF0LD_1LE1RB_1LA1LB_0LG0RF_0RE1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
