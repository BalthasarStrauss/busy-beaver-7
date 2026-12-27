(* BEC7_2114.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2114) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2114_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LA0RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2114_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LF1LC_1LA0RC_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2114_02 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD---_0RE0RD_1RF0LB_1LG1RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LC_1LD---_0LE0LD_1LF0RB_1RG1LE_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2114_03 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD0RB_0LE1LF_1LE0LF_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2114_04 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD0RB_0LE1RF_1LE0LF_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2114_05 : ~halts (TM_from_str "1RB1LF_0RC1LC_0LD0RE_1LB0LC_1RA---_1LC1RG_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_0RD0LE_1RB0RC_1LA---_1RC1LG_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2114_06 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RD1LC_1RE0RD_0LF0LG_0LA1LE_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2114_07 : ~halts (TM_from_str "1RB1LF_1LC---_1RF0RD_---1RE_0RC0RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1LF0LD_---1LE_0LC0LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2114_08 : ~halts (TM_from_str "1RB1LF_1LC0LF_1LD1RC_1LE0LD_1RF1RC_1RG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_1RD1LC_1RE0RD_1LF1LC_1LG0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2114_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE1LD_1LA0RD_0LF0RE_0LG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2114_10 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LB_1LA0RE_0RD1RC_1LG1LD_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_2114_11 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LB1RF_1RG0RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RB1LF_1LG0LB_---1RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2114_12 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RG_1RE1RD_1LA0RC_1RE0LF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LG_1LE1LD_1RA0LC_1LE0RF_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2114_13 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1LA_1LE1LD_1RF0LD_1LC0RG_0RF1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_2114_14 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RE_1LB0LB_1RA1RF_---0RG_0LD0RE") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2114_15 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LC1LD_0RF1LE_1RB1LE_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_2114_16 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RF1LD_1LA0LD_1RG1RC_0RE---_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0LF1RD_1RA0RD_1LG1LC_0LE---_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2114_17 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LF1LD_1RE1LD_0RB0RE_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2114_18 : ~halts (TM_from_str "1RB1LG_0RC0LG_1LD---_1RE1LD_0LF0RE_1RD1LB_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2114_19 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RA_0LE---_1RF1LA_1LG0LD_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2114_20 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LE_0LC1RA_1LF---_0RD1RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2114_21 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LF_0LE1LA_1RC1LE_1RB1LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2114_22 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LF_1RC0LD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2114_23 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RD1LC_1RE0RD_0LF1LB_0LA1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2114_24 : ~halts (TM_from_str "1RB1LG_1LC---_0RF1RD_1RF0LE_1LD1LE_1LA0RC_0RE1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
