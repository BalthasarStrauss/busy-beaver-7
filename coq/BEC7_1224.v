(* BEC7_1224.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1224) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1224_00 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LG_1LE0LA_1RF1LE_0RB0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1224_01 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LC_1LG1RE_1RF0RE_0LB1RB_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1224_02 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LC_1LA0RE_0RG1RF_1RG0RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RC_1RA0LE_0LG1LF_1LG0LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1224_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1LD_0LE0RB_1LC0LF_---1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1224_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_1RE1RC_1RF---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_1LE1LC_1LF---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1224_05 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RC1RD_0RA0RE_1LF0RE_0LF0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_1LC1LD_0LA0LE_1RF0LE_0RF0RA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1224_06 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1RA0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1224_07 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LF_0LE1LD_1RF1LA_1RG0LG_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1224_08 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RA1LB_1RE0LD_0RE0RF_0LA1RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1224_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB1LE_0RG1RB_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1224_10 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_1LE1LC_1LB0RF_0LD---_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1224_11 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_0LF1LC_0RC0RD_0LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1224_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RD_1LE0RA_0LF---_1LG0LF_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1224_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LF_0LA1RE_0LC---_0LD1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1224_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1LB1RF_0RG---_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1RB1LF_0LG---_1LE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1224_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG1RF_0RE0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG1LF_0LE0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1224_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RG_1LA0LE_0RF1LF_0LD---_0LB1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1224_17 : ~halts (TM_from_str "1RB1LD_1RC0RD_0RD---_1LE1RD_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_0LD---_1RE1LD_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1224_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1LA0LF_---0LG_0RE0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1224_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1LC0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1224_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1224_21 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0RB0LE_0LF1RD_0RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1224_22 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0LC0LE_1LF0LA_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1224_23 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1RD_1LE0RD_0LA1RF_1LB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1224_24 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RC_1LA0RB_1RD0LE_1RC0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LC_1RA0LB_1LD0RE_1LC0LG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
