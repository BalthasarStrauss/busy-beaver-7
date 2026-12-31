(* BEC7_2249.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2249) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2249_05 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0LF_1RE0RA_1LF0RE_0RG0LC_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1LD0RF_1LE0LA_1RF0LE_0LG0RC_1LC0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2249_06 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0LF_1RE0RA_1LF0RG_0RB0LC_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1LD0RF_1LE0LA_1RF0LG_0LB0RC_0RD0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2249_07 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0LG_1RE0RA_1LF0RE_0LC0LC_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1LD0RG_1LE0LA_1RF0LE_0RC0RC_0LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2249_08 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0RC_0RA1LE_1LA1LE_1LB1RG_1LF0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2249_09 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0RG_1LF0LE_0RC1LA_1LB0LC_1RB1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2249_10 : ~halts (TM_from_str "1RB---_1RC1LF_0LD1RE_1LB0RE_1LC0RE_1LA0LG_0RE0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2249_11 : ~halts (TM_from_str "1RB---_1RC1LF_0LD1RG_1LA1LE_1LB1LD_0RG0LB_0LD0RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2249_13 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LC_1RE0LB_1LB1RG_0LC0RC_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RC_1LE0RB_1RB1LG_0RC0LC_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2249_14 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RG_1LE0RE_0LF1LB_0LA0LE_0LA1RB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F G [1] [0] [1;1;0] [1;1;1] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2249_16 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RG_1LE0LD_1RF1LD_0RG0RC_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LG_1RE0RD_1LF1RD_0LG0LC_1LA0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2249_17 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_0RE0LG_1LA0RD_1LB1LD_0LF1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2249_19 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RG_0RE0LB_1LC0RG_1LB0LG_0LA1LD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2249_20 : ~halts (TM_from_str "1RB---_1RC1LG_0LC1RD_0LE0RB_1LA1LF_1LB1LE_0RD0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2249_23 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1RC_0RE1RG_1LE0LF_1RB0LF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0LD1LC_0LE1LG_1RE0RF_1LB0RF_1LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2249_24 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RB_1LB0LE_1LA1LF_1LD0LF_1LC0RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B B [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.
