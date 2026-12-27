(* BEC7_2049.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2049) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2049_00 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0RC_0LE1RF_1LA1LD_1RC0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2049_01 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LG0LA_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2049_02 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0RG_1LE0RD_0LE0LA_1LA0RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0LG_1RE0LD_0RE0RA_1RA0LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_2049_03 : ~halts (TM_from_str "1RB1LG_0LC---_1LC0RD_1RE0RA_1RF1RD_0LA0RC_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1RC0LD_1LE0LA_1LF1LD_0RA0LC_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G G [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2049_04 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LA0LB_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2049_05 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD---_1RE1RD_1LF0RA_1RB1LB_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_1LD---_1LE1LD_1RF0LA_1LB1RB_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2049_06 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RC_1LE0RC_1LG0LF_1RA---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2049_07 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LE_0LC1RA_1LF---_0RD0LD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2049_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LE_1LC0LF_1LA---_0RG1LF_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2049_09 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RB_0LE1LA_1RC0LF_1LE1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2049_10 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_0LE0RD_1LF0RB_1RE0LG_0RF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2049_11 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_1RE0RD_0LE1LF_0LG1RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2049_12 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LG1LD_1RE1LD_1RF0RE_0LB1RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2049_13 : ~halts (TM_from_str "1RB1LG_1LC1RD_---1LD_1RE1LD_1RF0RE_0LG1LB_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2049_14 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LD_1RE1LC_1RB0RE_1LG0RB_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2049_15 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD0RE_1LB1LD_1RC0RC_---1LA_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2049_16 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LG1RE_---1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2049_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RA_1LF1LE_1RD0LF_1LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2049_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RD_0LD1LE_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_2049_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RF_1LA1LE_0LC0RD_0LE1LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2049_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RF_1LE1LD_0LA---_1RC1RA_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2049_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0RE_1LE0LF_0LA1LC_1LG1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2049_22 : ~halts (TM_from_str "1RB1LG_1RC1LA_1RD1RF_1LE---_1LF0RE_0LF1RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RA_1LD1LF_1RE---_1RF0LE_0RF1LG_1RB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2049_23 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD0RC_1RB1LE_---0LF_1RA0LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_2049_24 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD---_1LA1RE_1RF0LD_1RD0RF_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD---_1RA1LE_1LF0RD_1LD0LF_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F G G [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.
