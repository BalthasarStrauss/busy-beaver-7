(* BEC7_529.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 529) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_529_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RE0RB_0RC0RG_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1LE0LB_0LC0LG_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_529_01 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD0RE_1RE1RD_1LF1LC_---1LG_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD0LE_1LE1LD_1RF1RC_---1RG_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_529_02 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RF1LD_0LE1LC_1RA1LA_1LD0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_529_03 : ~halts (TM_from_str "1RB1LF_0LC1RE_---0LD_1LA1LD_0RA0RE_0LF0LG_0LD1LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_529_04 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1LA_1LE0LB_1RF0LD_1LC0RG_0RF1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_529_05 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1LC_0LE0RD_1RC1LB_1LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_529_06 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LE0LD_1LB---_1RF0LE_0RF0RA_0LB0RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_529_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LA_1RG0RB_1LA0LD_1LA---_1LE1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F D B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_529_08 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RG_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LG_1LD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_529_09 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LA0LD_0RE0LC_0RA0RF_1RG---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RA0RD_0LE0RC_0LA0LF_1LG---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_529_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1LE_1LA1RE_1RD0RC_1LG0LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_529_11 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD---_1LE0RD_0LB1LE_1LE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_529_12 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_1LC0LF_1LG0LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_529_13 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_0LE1RA_0LG1LA_0LA1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_529_14 : ~halts (TM_from_str "1RB1LF_1RC1RA_0LD0RD_1RA1LE_1RC0LE_0RG1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LA_0RD0LD_1LA1RE_1LC0RE_0LG1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_529_15 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RG_1LB1RG_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD0LG_1RB1LG_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_529_16 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LF1LD_0LE---_0RC1LC_1LG0RB_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_529_17 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1RE---_1RC0RF_1LE1LF_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_529_18 : ~halts (TM_from_str "1RB1LG_0RC1LC_1RD1LF_0LE0RD_0LA1LA_1LC0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_529_19 : ~halts (TM_from_str "1RB1LG_0RC1LC_1RD1LF_0LE0RD_0LA1LA_1LC0LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_529_20 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0RB_1LE0LA_1RB1LF_0LD0RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_529_21 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD0LC_0RD1RE_1LF0RD_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_529_22 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1LD_0RE0LA_1RF1RE_1LA0RC_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1RD_0LE0RA_1LF1LE_1RA0LC_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_529_23 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_0LC1LG_1LB1RF_1RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_0RC1RG_1RB1LF_1LC0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_529_24 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RC1RD_0LG1LE_---1LF_1RB1LF_0LA1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
