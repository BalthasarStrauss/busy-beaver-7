(* BEC7_828.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 828) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_828_00 : ~halts (TM_from_str "1RB0LA_0LC1LB_1RE1LD_0LE1LA_1RF1LG_1LB0RF_---1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_828_01 : ~halts (TM_from_str "1RB0LA_0LC1RD_0LE1LD_0LE0RG_1LF---_1LA0LG_0RD0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_828_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0LG0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_0RG0LD_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_828_03 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LG_1RB0RF_1RG1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RG_1LB0LF_1LG1RB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_828_04 : ~halts (TM_from_str "1RB0LA_1LC0LD_1RE1LA_1LG0RC_1RD1RF_0RD---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_1LE1RA_1RG0LC_1LD1LF_0LD---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_828_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LF1LA_0RF1RE_1LF0RG_1RB1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0RF1RA_0LF1LE_1RF0LG_1LB1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_828_06 : ~halts (TM_from_str "1RB0LA_1LC1LB_0RE1LD_1LA1RE_1RD0RF_0RG0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RB_0LE1RD_1RA1LE_1LD0LF_0LG0LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_828_07 : ~halts (TM_from_str "1RB0LA_1LC1LE_1RD1LD_1LA1RG_0RF0LE_0RD---_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_1LD1RD_1RA1LG_0LF0RE_0LD---_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_828_08 : ~halts (TM_from_str "1RB0LB_0RC---_1RD1LG_0LE0RD_0LA1LF_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_828_09 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RD_1LE1RA_1RB0LE_0RG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LF_1RD1LD_1RE1LA_1LB0RE_0LG0RD_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_828_10 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LC1LD_1LE0LG_1RF0LE_0RF0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_828_11 : ~halts (TM_from_str "1RB0LB_1RC0RG_0RD---_1RE0RA_1LF1RD_0LB0LF_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_0LD---_1LE0LA_1RF1LD_0RB0RF_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_828_12 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1LF_0LA0RD_---0LF_1LC0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_828_13 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD1RF_---0LE_1LA0LB_0RB0RG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_1RD1LF_---0RE_1RA0RB_0LB0LG_1RE0LC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F A (@nil Sym) (@nil Sym) [1;0;1] [1;1;1] [1;0;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_828_14 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD1LB_0LF1LE_1LA1LD_1RG---_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_828_15 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LC_1RB0RA_1LA0RF_0RG0RE_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_828_16 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RC_1LE1LF_0LA0LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_828_17 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0RC_1LE1RC_1LF0LE_0RG1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LF_1LD0LC_1RE1LC_1RF0RE_0LG1RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_828_18 : ~halts (TM_from_str "1RB0LC_1LA0LE_0LD1LC_1RA1LG_1RF1LE_0RA0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_828_19 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0LB_0LG1LE_1RF1LE_0RD0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_828_20 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LC_1LE0LF_1LA1LC_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_828_21 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD---_1LA1LG_0RF1RA_1LD0RE_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_828_22 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RE1LD_1LA1LF_0RB1RA_1LA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_828_23 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LA0RF_1LG1LE_1LB0LE_0RC1LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_828_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1RF_0RE1LD_0LF0LC_1RA0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1LF_0LE1RD_0RF0RC_1LA0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.
