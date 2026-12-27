(* BEC7_1086.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1086) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1086_00 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE---_1RF---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1086_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_---1LD_1RE1LF_0LG1RF_1LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1086_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_0RG0LD_1RA1LD_0LF0LC_1LE---_0RB1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1086_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE0LG_1LC0LD_1RA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1086_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE0LB_1LC0LE_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1086_05 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE0LE_1LC0LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1086_06 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_1RC0LE_1LC0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1086_07 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RE0LD_1LB0LB_1RA1LE_1RC0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1086_08 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RF0LD_1LE---_1LC0LG_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1086_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1LD_1LE1RF_1RC---_1LC1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1086_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1RD_1RG0LE_---1LF_1LG0LD_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1086_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_0RB1LF_1RD---_1LG0LF_1LD1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1086_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0RC_1LC0LG_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1086_13 : ~halts (TM_from_str "1RB0RA_1LC1RE_---0RD_1LG1LE_0LF0LC_1LG0LD_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1086_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LF1LD_0LE---_1LB0LG_1RA1LF_0RD0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1086_15 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD0LE_1RA1LC_1LF1RA_0LG0LF_0LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=001 *)
Lemma bec7_1086_16 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD1RA_0LB0LE_1LF0LE_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RA_1RD1LA_0RB0RE_1RF0RE_1RB1RG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E F [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1086_17 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD1LC_1RF1RE_0LB---_1RA1LG_0LE0LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1086_18 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_0RD0LE_0LG1LF_1LD---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1086_19 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LG1LD_1LE---_1LF0LE_1RA1LE_1RB0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1086_20 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RE1LF_1RB0LD_0LG0LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1086_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LC_1LB0RF_1RE0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RC_1RB0LF_1LE0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1086_22 : ~halts (TM_from_str "1RB0RB_1LC1RB_---1RD_1LE0RD_0LE1RF_0LG1RA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_---1LD_1RE0LD_0RE1LF_0RG1LA_1LE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_1086_23 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD0RA_1LE1RA_---0LF_1LB0LF_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD0LA_1RE1LA_---0RF_1RB0RF_1RC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1086_24 : ~halts (TM_from_str "1RB0RC_0LA0RF_1RD0LC_0RE1RD_1LF1RB_1LC1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LF_1LD0RC_0LE1LD_1RF1LB_1RC1LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.
