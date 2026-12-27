(* BEC7_496.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 496) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_496_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RB_1LD0LE_1LA1LF_0LG0LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_496_01 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD1RC_0LG0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_496_02 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RA1LD_1LA1LC_0LC0RE_1LG0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_496_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_1RC1LC_1LA1LG_1RC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_496_04 : ~halts (TM_from_str "1RB1LF_1LC0LF_1LD1RC_1LE0LD_1RA1RG_---0RE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_1RD1LC_1RE0RD_1LA1LG_---0LE_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_496_05 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LE0RD_0RB0RD_1RA0LF_---1LA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_496_06 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RE0LD_1LB0LD_0LG0RA_0RF0RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LE0RD_1RB0RD_0RG0LA_0LF0LE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_496_07 : ~halts (TM_from_str "1RB1LF_1LC1RB_0RD0LC_1RE0RG_1LA0RD_0LC---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_0LD0RC_1LE0LG_1RA0LD_0RC---_1RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_496_08 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RB_0LG0LE_1LD0LF_1LA0LA_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_496_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RB_1LE0LF_0LG0LF_1LA1LE_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_496_10 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1RE1LD_0LB0RE_1RD0LG_0LF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_496_11 : ~halts (TM_from_str "1RB1LG_0LC---_1LD1RC_1RE1LD_1RF0RE_0LG0RB_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_496_12 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE1LF_0LC---_0RF0LG_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_496_13 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LF0LD_0LE---_0RB0RE_1LA1LF_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F E B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_496_14 : ~halts (TM_from_str "1RB1LG_0RC0RD_0RD0RB_1LE0LG_1LF1LG_1LD---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_496_15 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD---_1LE0RD_0LE1RF_1LA0RB_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD---_1RE0LD_0RE1LF_1RA0LB_1RF1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_496_16 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RB_0LE1RB_1LF1LA_---1LC_0LA1RF") c0.
Proof. solve_bec7_vm 1000%N 2%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_496_17 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RF_0LD1LA_1RC1RC_0RB1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD0LF_0RD1RA_1LC1LC_0LB1LF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_496_18 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD0LC_0RD1RE_1LF0RE_0LB0LA_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_496_19 : ~halts (TM_from_str "1RB1LG_1LC0LG_1RD0LB_1RE1LD_0RF0RE_0LG0RD_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_496_20 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LG_0RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_496_21 : ~halts (TM_from_str "1RB1LG_1RC---_0LC1LD_0LG1LE_1RF0LE_0RF0RG_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_496_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LE1LA_0LF---_1RB1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_496_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1RD_0LE1LF_0LA1LD_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_496_24 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RC_1LD0LE_0RF1LE_0LG0LB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
