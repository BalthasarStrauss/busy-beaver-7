(* BEC7_445.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 445) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_445_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RD1LC_1LA0RD_0LF1LD_0LA1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_445_01 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LD1LC_1RE---_0LF1LA_1RG0LE_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_445_02 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD1RC_1LE0LD_1RA1RG_---0RE_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD1LC_1RE0RD_1LA1LG_---0LE_0LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_445_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LC1LD_1RA1RE_1RB1LE_0LA0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_445_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LD_0LE0RF_1LC0LG_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_445_05 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RG_1LE0RC_0LF---_1LA0LF_0LG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_445_06 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_0RB1LE_0LG0LF_0RE---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_445_07 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD1RE_0RE---_1LB0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD1LE_0LE---_1RB0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_445_08 : ~halts (TM_from_str "1RB1LG_0LC---_1RD1RC_1RE0RD_0RF0RB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LD1LC_1LE0LD_0LF0LB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_445_09 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1RC0LE_0LF1RG_0RG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_445_10 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE0LG_1RF---_1RB1LF_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_445_11 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE1LD_1RF0LA_1RB1LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_445_12 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LF0LD_1RE1LD_0RF0RE_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_445_13 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RF_1LE1RA_1LB1LD_1LG0RF_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_445_14 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA1LE_---0RF_0RE1LB_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_445_15 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC1LD_0RE0LF_1LC0LA_1RE1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_445_16 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD0RB_1LE0LA_1LF1LE_1RC0LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_445_17 : ~halts (TM_from_str "1RB1LG_1LB1RC_0LA1LD_0LC1LE_1RF1LE_1RD0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_445_18 : ~halts (TM_from_str "1RB1LG_1LB1RC_0LC1LD_0LG1LE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_445_19 : ~halts (TM_from_str "1RB1LG_1LC---_1LD1RC_0LE0LD_1RE0RF_1LD0RA_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RD1LC_0RE0RD_1LE0LF_1RD0LA_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=01 *)
Lemma bec7_445_20 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LB_1LB0RE_1RD0RE_0LA0LC_0LE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat B E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_445_21 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RC1RD_0LD1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_445_22 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RD0LB_0LF0RE_0RD1RC_0LD1LA_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_445_23 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RE0LD_1LB0LC_0RA1RF_1LC1RC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LE0RD_1RB0RC_0LA1LF_1RC1LC_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_445_24 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RD0LC_0LE0RF_---1LB_1RB1RG_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LD0RC_0RE0LF_---1RB_1LB1LG_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
