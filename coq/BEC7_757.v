(* BEC7_757.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 757) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_757_00 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD0RD_1LE0RC_1LA1LE_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_757_01 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0RC_0LE0RE_---1LA_0LG1LG_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_757_02 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE0LG_0LF---_0LC0LC_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_757_03 : ~halts (TM_from_str "1RB1LG_0LC1RD_0LE0RD_0RB0RD_1RF---_1LA1LF_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F D B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_757_04 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RB_0LE0LA_1RA1LF_0LB0LG_0LA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_757_05 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RB_1RE1RA_0LF0RG_1RE1LF_0LA0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_757_06 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD---_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD---_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_757_07 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD0LC_1RE1LC_1RF0RE_0LB1RE_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_757_08 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LB_1RE0RE_1LF0RD_1LG1RF_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_757_09 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LC0LD_0LE0RF_1RD1RE_1LA1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RC0RD_0RE0LF_1LD1LE_1RA1LF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_757_10 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RD1LC_1RE0RD_0LF0LB_0LA1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_757_11 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LD_1LE0RD_0LF1LE_1RC1LA_0RG0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_757_12 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0RC_0LB0LG_0RA0LF_0LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_757_13 : ~halts (TM_from_str "1RB1LG_1RC0LF_1RD0RD_1RE0RC_0LF0LA_0LB1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_757_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_---1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_757_15 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_1RF1LC_1RB1LE_0LF0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_757_16 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RB_1LG1LE_0LF1LB_---1RD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_757_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD---_1RE1RD_1LF0RF_0LB0LA_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_757_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RB_1RE1LD_0RF0RG_0LG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_757_19 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD0RB_1RE1LC_1LF0LA_1LA0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_757_20 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD1RE_1LB1LD_0LF0RE_1LA---_1LC0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_757_21 : ~halts (TM_from_str "1RB1RA_1LC---_1LE0RD_0RC1RC_0LE1LF_1LG1LG_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_1RE0LD_0LC1LC_0RE1RF_1RG1RG_1LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_757_22 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RC1LD_0LE0LD_0RF1LB_0RF1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_1LC1RD_0RE0RD_0LF1RB_0LF1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D E [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_757_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC0LC_1LB0RF_1LB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC0RC_1RB0LF_1RB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_757_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF---_1LA1RG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF---_1RA1LG_0RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
