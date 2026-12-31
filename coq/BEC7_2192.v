(* BEC7_2192.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2192) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2192_00 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD0RG_0RF0LE_0LA0LD_1RA---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LD_1RD0LG_0LF0RE_0RA0RD_1LA---_0RA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2192_01 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LB0RG_1LB0LE_0RE1LF_0LD---_1RA0RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2192_02 : ~halts (TM_from_str "1RB0RD_1RC1RD_1RD1LE_1LC0RA_1LC0LF_1LC0LG_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2192_05 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RC_1LB1RA_1LD0RF_1RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LC_1RB1LA_1RD0LF_1LB1LG_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2192_06 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RG_0LD1RE_1LF0RF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1LG_0RD1LE_1RF0LF_1LB0RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2192_07 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1LA_0LE---_0LG1LF_1LG1LC_1RF0LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2192_08 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD1LG_0LE0RA_1LF1LC_1LA1RA_1RB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2192_14 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1RC_1RD1RA_1LF0RC_1LG0LG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1LC_1LD1LA_1RF0LC_1RG0RG_0LE0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2192_16 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LB0LG_1RB1RC_0LC0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA0RD_1RB0RG_1LB1LC_0RC0LE_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2192_17 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LE0RD_1RF0RB_0LD0LE_1RA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RE0LD_1LF0LB_0RD0RE_1LA0LG_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A E [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2192_19 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_1LB0LD_1RB1RF_1RG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_1RB0RD_1LB1LF_1LG---_0RC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2192_20 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_1LB1RG_1RB1RF_1RG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_1RB1LG_1LB1LF_1LG---_0RC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2192_21 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RE0LD_1LB0LC_1RB1RF_---0LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LE0RD_1RB0RC_1LB1LF_---0RA_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2192_22 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LA_1RF0LD_0RB0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RA_1LF0RD_0LB0LG_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2192_23 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA1LC_1LC0RD_1LC0LF_1LG0LD_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2192_24 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LE0LD_1LB0LD_0LF0RG_0RF1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RE0RD_1RB0RD_0RF0LG_0LF1LA_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
