(* BEC7_2218.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2218) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2218_01 : ~halts (TM_from_str "1RB---_0LC0RC_1LE0RD_1LB0RA_1RF0LG_1RD1RE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1RE0LD_1RB0LA_1LF0RG_1LD1LE_0LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat F G [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2218_02 : ~halts (TM_from_str "1RB---_0LC0RC_1LE0RD_1LB0RA_1RF0LG_1RD1RE_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1RE0LD_1RB0LA_1LF0RG_1LD1LE_1LD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat F G [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_2218_03 : ~halts (TM_from_str "1RB---_0LC0RD_0LD0LD_1RA1RE_1LF0RG_0LF1LC_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RD0RD_1LA1LE_1RF0LG_0RF1RC_0LE1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2218_04 : ~halts (TM_from_str "1RB---_0LC0RD_0LD1RD_1RE1RA_1LF0RB_1LD0LG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RD1LD_1LE1LA_1RF0LB_1RD0RG_1RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2218_06 : ~halts (TM_from_str "1RB---_0LC0RD_0LF0LD_1RE1LB_1RA0RE_1LG0RB_1RE1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2218_07 : ~halts (TM_from_str "1RB---_0LC0RD_0LG0RD_1RE1RA_1LF0RC_1RC0LF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RG0LD_1LE1LA_1RF0LC_1LC0RF_1LD1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2218_08 : ~halts (TM_from_str "1RB---_0LC0RD_1LF0LD_1LE0RF_0LB0LE_1RG1LC_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2218_11 : ~halts (TM_from_str "1RB---_0LC0RD_1RB1RD_1RE1RA_1LF0RB_1LD0LG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1LB1LD_1LE1LA_1RF0LB_1RD0RG_1RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2218_12 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LB_1LE0RG_0LG0LF_1LA1LB_1LC0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G G [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2218_13 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0RB_1RE1RA_1LF0RB_1LD0LG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1LD0LB_1LE1LA_1RF0LB_1RD0RG_1RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2218_14 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0RD_1RE1RA_1LF0RB_0RC0LG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1LD0LD_1LE1LA_1RF0LB_0LC0RG_1RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2218_15 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0RD_1RE1RA_1LF0RB_1RC0LG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1LD0LD_1LE1LA_1RF0LB_1LC0RG_1RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2218_16 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0RD_1RE1RA_1LF0RB_1RG0LF_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1LD0LD_1LE1LA_1RF0LB_1LG0RF_0RG1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2218_17 : ~halts (TM_from_str "1RB---_0LC0RD_1RD1RD_1RE1RA_1LF0RB_1LD0LG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1LD1LD_1LE1LA_1RF0LB_1RD0RG_1RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2218_19 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LC_0RE0LG_0LF0RE_1RA---_1LE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2218_20 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LC_1RA0LF_0LD0RE_1LE0LG_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2218_21 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LC_1RA0LG_0LF0RE_0RC---_1LE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2218_22 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LC_1RA0LG_0LF0RE_1RA---_1LE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2218_23 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LC_1RA0LG_0LF0RE_1RA---_1LE1RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2218_24 : ~halts (TM_from_str "1RB---_0LC0RE_0LE1RD_0RB1LG_0LF1LD_1RA0LF_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.
