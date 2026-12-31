(* BEC7_2212.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2212) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2212_00 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0RC_0LA1LD_0LB0RB_1LG1RD_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2212_01 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0RC_0LA1RG_0LB---_1LG1LD_0LE1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2212_02 : ~halts (TM_from_str "1RB1RF_0LC---_0RD0LC_1LE1RA_1LC1RG_0RE0RE_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0LD0RC_1RE1LA_1RC1LG_0LE0LE_1LE1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2212_06 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RA1RD_1LE1RG_1RB0LF_0RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1LA1LD_1RE1LG_1LB0RF_0LC0RE_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2212_09 : ~halts (TM_from_str "1RB1RF_0LC1LF_---0LD_1LE0LA_1LA1LG_0RA1RF_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2212_10 : ~halts (TM_from_str "1RB1RF_0LC1LF_1RB0LD_1LE0LA_1LC1LG_0RA1RF_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2212_11 : ~halts (TM_from_str "1RB1RF_0LC1RA_0LD0RB_1LE0LA_1LA1LG_0RA1LB_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2212_12 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LA0LD_1LE0LA_1RA1LD_0RA1RF_---1RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D F [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2212_13 : ~halts (TM_from_str "1RB1RF_0LC1RG_0RA0LD_1LE0LA_1RA1LD_0LG1RF_---1RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D F [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2212_14 : ~halts (TM_from_str "1RB1RF_0RC---_0RD---_1LE1RA_1LF0LE_0RG1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD---_1RE1LA_1RF0RE_0LG1RG_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2212_15 : ~halts (TM_from_str "1RB1RF_0RC---_0RD1RC_1LE0RA_1LF1LC_1RD0LG_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD1LC_1RE0LA_1RF1RC_1LD0RG_0RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2212_16 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_0RE0LD_0LF1LC_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_0LE0RD_0RF1RC_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2212_17 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LA_0RD0LE_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RA_0LD0RE_0RC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2212_18 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE1RB_1RB0LE_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE1LB_1LB0RE_1RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2212_19 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RA_1LE1RA_1RB0LE_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1LA_1RE1LA_1LB0RE_0RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2212_20 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RA_1LE1RA_1RB0LE_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1LA_1RE1LA_1LB0RE_0RD0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2212_21 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RA_1LE1RE_1RB0LE_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1LA_1RE1LE_1LB0RE_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10110 *)
