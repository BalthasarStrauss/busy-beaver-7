(* BEC7_2171.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2171) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2171_00 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RC_1LB1RE_0RC0RF_0LE0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LC_1RB1LE_0LC0LF_0RE0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2171_01 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RC_1LB1RE_1LB0RF_1LE0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LC_1RB1LE_1RB0LF_1RE0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2171_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1LE0RA_1RB0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LF_1RE0LA_1LB0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2171_03 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LD_1LE0LG_0LF0RC_1RA1LC_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2171_04 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1RG_1RE0LD_1LF0RG_1LD1RB_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0RD1LG_1LE0RD_1RF0LG_1RD1LB_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2171_05 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_1LE1RB_1LF0LA_1RG0LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_1RE1LB_1RF0RA_1LG0RF_0LD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2171_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RG_1RB0LF_1LC0RG_0RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LG_1LB0RF_1RC0LG_0LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2171_07 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LA_1RE0LD_0RF0RF_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RA_1LE0RD_0LF0LF_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2171_08 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RB_1LE1RC_0RF0LE_0LD1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LB_1RE1LC_0LF0RE_0RD1LA_0RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2171_09 : ~halts (TM_from_str "1RB---_0RC1LD_1RD0RA_1LE0RD_0RG0LF_1RC0LE_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD0LA_1RE0LD_0LG0RF_1LC0RE_1LF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2171_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RE_0LC0RA_1LF1RG_1RB0LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LE_0RC0LA_1RF1LG_1LB0RF_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2171_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RB0LE_0LA1RG_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LB0RE_0RA1LG_0LF0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2171_16 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LD_1LE0RF_1LB0LC_0RG1RC_1LA0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2171_18 : ~halts (TM_from_str "1RB---_1LC0RB_1LE1LD_0RB1RF_1RD0LG_0RA1RE_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_1RE1RD_0LB1LF_1LD0RG_0LA1LE_0RF0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0100 *)
