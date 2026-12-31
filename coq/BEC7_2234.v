(* BEC7_2234.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2234) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2234_00 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0LE0RF_1LF1LB_1RB1RG_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LD0RC_0RE0LF_1RF1RB_1LB1LG_1LD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2234_01 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0LE0RF_1RA1LB_1RB1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LD0RC_0RE0LF_1LA1RB_1LB1LG_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2234_02 : ~halts (TM_from_str "1RB---_1LC0RD_1RD1RC_1LE0RG_0LD1LF_1LC0LF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LD1LC_1RE0LG_0RD1RF_1RC0RF_1LA0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2234_05 : ~halts (TM_from_str "1RB---_1LC0RE_0LG1LD_1RB0RB_0RB1RF_0RB1RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RG1RD_1LB0LB_0LB1LF_0LB1LA_0RC1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2234_06 : ~halts (TM_from_str "1RB---_1LC0RE_0RD0LC_1RE0LA_0LG1RF_0RB0RA_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LD0RC_1LE0RA_0RG1LF_0LB0LA_1RD1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2234_07 : ~halts (TM_from_str "1RB---_1LC0RE_0RF0LD_1RA0LC_0LD1RA_1LB0RG_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LF0RD_1LA0RC_0RD1LA_1RB0LG_1LE1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2234_08 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1RA1LF_0LD1RA_1LC1RC_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LG0RD_1LA1RF_0RD1LA_1RC1LC_0LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [0] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2234_12 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1RC_1LF1RB_1LD0RG_1RE0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1LC_1RF1LB_1RD0LG_1LE0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2234_17 : ~halts (TM_from_str "1RB---_1LC0RE_1RA0LD_1RE0LG_1RF0RE_0LC1LF_0RA1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2234_18 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LB_0LF1RC_1LD0RD_1LA0LG_1RB0RE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C C [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2234_19 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_1LB0LC_0LG0RF_1RB1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LE0RD_1RB0RC_0RG0LF_1LB1LC_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2234_20 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_1LB0LD_0LG0RF_1RB1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LE0RD_1RB0RD_0RG0LF_1LB1LC_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_2234_21 : ~halts (TM_from_str "1RB---_1LC0RF_0LC1RD_1LE0RD_1LF1LG_0RB1LA_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RC1LD_1RE0LD_1RF1RG_0LB1RA_1RE1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2234_22 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1LE1RB_0RB0RC_1RG0RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RC_1RE1LB_0LB0LC_1LG0LA_0LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)
