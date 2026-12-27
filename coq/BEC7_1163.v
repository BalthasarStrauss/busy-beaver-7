(* BEC7_1163.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1163) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1163_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LE_1LA1LE_0LC0RA_1LG---_1LD0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1163_01 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_0RB1LE_0LG0LF_0RE---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1163_02 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD---_1RE0RC_1LA0RG_0LF1RD_0LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D E [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1163_03 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RG0LD_1LE---_0LF1LE_1RA1LA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1163_04 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE1LD_1RF0LA_1RB1RC_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1163_05 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LA1LE_0LF---_0RB0LC_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1163_06 : ~halts (TM_from_str "1RB1LG_0LC1RF_0LA1RD_1RE0RD_0LE1LB_1RD1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1163_07 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RC_0LD0LE_1RF1RC_0RG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LC_0RD0RE_1LF1LC_0LG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1163_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RA_1LE---_1RA0LF_1LB1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1163_09 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LE_1RC1RA_1LF1LC_0RD---_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1163_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RA_1LE---_0LA1LF_0LA0LD_1LA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1163_11 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA1RC_1RG0RE_1LF1RE_1LD0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA1LC_1LG0LE_1RF1LE_1RD0RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1163_12 : ~halts (TM_from_str "1RB1LG_0RC1RA_0LD1RF_1LE---_0LF0LE_0RB1RD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_0RD1LF_1RE---_0RF0RE_0LB1LD_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1163_13 : ~halts (TM_from_str "1RB1LG_1LB1LC_0LD1LC_1RE1LD_0RF0RE_1LA1RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1163_14 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LB_0LF0RE_1LB0RD_0LA---_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1163_15 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LF1LD_0RE1LC_---0LB_1RA1LA_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1163_16 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LC0LD_1RD1RE_0RB1RF_---0LA_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RC0RD_1LD1LE_0LB1LF_---0RA_0LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1163_17 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA1LD_1LE---_1LF0LE_1RG0RC_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1163_18 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RC_0RE1RC_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LC_0LE1LC_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1163_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RE_0LA1LE_0LD1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1163_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0RF_1LE0LE_1RF1LD_0LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1163_21 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD---_0LE0RB_0LF1LF_1LG1LD_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1163_22 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD0LE_1RF1LC_1RD1LA_0LE0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1163_23 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1163_24 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD0RC_1RE0LE_1LF1RC_1LA1RA_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.
