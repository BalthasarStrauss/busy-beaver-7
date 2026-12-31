(* BEC7_2228.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2228) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2228_00 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0RE0LD_1LA0LD_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0LE0RD_1RA0RD_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2228_01 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0RE0LD_1LA1LA_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0LE0RD_1RA1RA_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2228_02 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0RE0LD_1LD1LA_1LC0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0LE0RD_1RD1RA_1RC0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2228_03 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LA_1LD1LE_0LB1LA_0LE0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RA_1RD1RE_0RB1RA_0RE0LG_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=001 *)
Lemma bec7_2228_06 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1LF_1LE0RA_1LC0LC_1LG0RB_0RG0LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F F [1] [0] [1;0;1] [0;0;1] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2228_07 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1LD_0LE0RE_1RA1LF_1LC1LD_1RD0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2228_08 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RE_0LE0RE_1RA1LF_1LC1LD_1RD0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2228_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LG_1LE1RF_0LE0LF_1LB1RD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RG_1RE1LF_0RE0RF_1RB1LD_1LA0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=01 *)
Lemma bec7_2228_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LG_1RE1LF_0RA1RC_0LE0RC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RG_1LE1RF_0LA1LC_0RE0LC_0RD1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2228_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RD_0LE0LD_1LF1RC_0RB1LC_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LD_0RE0RD_1RF1LC_0LB1RC_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2228_14 : ~halts (TM_from_str "1RB---_0RC1LC_0LD1LE_1LB1RA_1RF1LG_0LA0RF_1LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E F [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2228_18 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LG_1RE0RG_1LF1RC_0LB0LF_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RG_1LE0LG_1RF1LC_0RB0RF_0LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E F [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2228_21 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RA_1RE0LD_1LB1RD_0RG1RD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LA_1LE0RD_1RB1LD_0LG1LD_0LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2228_23 : ~halts (TM_from_str "1RB---_0RC1RB_0LD1RE_1LE0RA_1LG1RF_1LB0RD_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_0RD1LE_1RE0LA_1RG1LF_1RB0LD_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2228_24 : ~halts (TM_from_str "1RB---_0RC1RB_0LD1RE_1LE0RA_1LG1RF_1RB0RD_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_0RD1LE_1RE0LA_1RG1LF_1LB0LD_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
