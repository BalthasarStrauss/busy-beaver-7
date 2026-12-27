(* BEC7_2112.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2112) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2112_00 : ~halts (TM_from_str "1RB1LC_1LB1RA_1RD0LC_0LA0LE_1LD0RF_1RG---_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1LD0RC_0RA0RE_1RD0LF_1LG---_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2112_01 : ~halts (TM_from_str "1RB1LC_1LC0LG_1RD1LB_1RF0RE_1RC0RD_1LC---_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2112_02 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LC_1RA0LE_0LF0RF_1RE1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2112_03 : ~halts (TM_from_str "1RB1LC_1RC0LG_0LD0RF_1LE0LA_1LB---_0RC1RB_1LB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2112_04 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA1LE_0LG1LF_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2112_05 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2112_06 : ~halts (TM_from_str "1RB1LD_0LC1RB_0LC1RD_1LA0RE_0RG1RF_---0RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_0RC1LD_1RA0LE_0LG1LF_---0LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_2112_07 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LE0LD_1RA0LC_1LA1LG_0RB0RF_---1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_2112_08 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_---0RF_1RG0RB_0LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2112_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LG0RF_0LE0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2112_10 : ~halts (TM_from_str "1RB1LD_1LC0LC_1LA1RA_1LF0RE_0RD1RD_0LG1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RC_1RA1LA_1RF0LE_0LD1LD_0RG1RC_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2112_11 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_0RC1LC_1LB1LE_0RG1RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2112_12 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_---1LE_1RD1LA_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2112_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LD_0LF1RE_1RB1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2112_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1LB1RF_0RG---_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1RB1LF_0LG---_1LE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2112_15 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RC_1LF1LE_0LB---_1LB0LA_0LC1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2112_16 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD0LE_0LA1LC_1RF1LE_0RB0RF_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_2112_17 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RE_1LA1LE_---1LF_1RG0LF_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2112_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LB0LF_1LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2112_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0LG_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2112_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1RD0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2112_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_0LF1LG_0RB1LC_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2112_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LE1RD_1LA0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2112_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_---1LE_1LB1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2112_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_0RF0LG_0LB0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
