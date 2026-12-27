(* BEC7_1470.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1470) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1470_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_0LD1RF_1LB0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_0RD1LF_1RB0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1470_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RA_0RG1RF_0LD0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LA_0LG1LF_0RD0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1470_02 : ~halts (TM_from_str "1RB0LA_0RC1RC_1RD1RE_1LA0RF_0LB0LG_0RD---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1470_03 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_1LB1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LB_1RB1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1470_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RD_1RB1RF_1RG1LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LD_1LB1LF_1LG1RD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1470_05 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RE_1LA1RG_1LE0RB_---1RD_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LE_1RA1LG_1RE0LB_---1LD_1LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1470_06 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RD_1LA1RE_1RB0RF_---0RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LD_1RA1LE_1LB0LF_---0LA_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1470_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RD1LA_0RB1RE_1RF1RG_1RB1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LD1RA_0LB1LE_1LF1LG_1LB1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1470_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RG0LC_1RF---_1RG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LG0RC_1LF---_1LG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1470_09 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RD0LC_1LA1RD_0RF0RB_1RF0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LD0RC_1RA1LD_0LF0LB_1LF0RG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1470_10 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RG0LD_1RE0LC_0RF---_1LA1RF_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LG0RD_1LE0RC_0LF---_1RA1LF_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1470_11 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_1LF1RE_0RC0LD_0RG1LE_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_1RF1LE_0LC0RD_0LG1RE_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1470_12 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1470_13 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD---_1LE0LD_0RF1RE_1LG0RE_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD---_1RE0RD_0LF1LE_1RG0LE_1RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1470_14 : ~halts (TM_from_str "1RB0LB_0RC---_1RD0RF_0LE0RD_0LA1LF_1LG1LF_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1470_15 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RF_1LA0LD_1RD0RF_1RG0RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD1LF_1RA0RD_1LD0LF_1LG0LC_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1470_16 : ~halts (TM_from_str "1RB0LB_1LC0RA_1LD1LB_0RE0RF_0LA1RF_0LG1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LA_1RD1RB_0LE0LF_0RA1LF_0RG1LD_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;1] [0;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1470_17 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_0RA1LG_0RF0LA_0LB1RF_0RE---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F F [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1470_18 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LC0LD_1LE1LA_1RF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1470_19 : ~halts (TM_from_str "1RB0LB_1LC1RB_---1LD_1LA0RE_1LG1RF_1RE1RD_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LB_---1RD_1RA0LE_1RG1LF_1LE1LD_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1470_20 : ~halts (TM_from_str "1RB0LB_1RC0LF_0LD0RG_0LA1LE_---1LA_1LB1RF_0RC1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1470_21 : ~halts (TM_from_str "1RB0LB_1RC0RB_1LD0LE_1LF1LE_0LC0RA_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1470_22 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD1RG_1RE---_0LF1RC_0RG1RF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1RA_1LD1LG_1LE---_0RF1LC_0LG1LF_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1470_23 : ~halts (TM_from_str "1RB0LC_0LC---_1RF0LD_1LE1LC_1RF1LA_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1470_24 : ~halts (TM_from_str "1RB0LC_0LC0RB_1LG1LD_1RE1LB_1RF1LE_0LD0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
