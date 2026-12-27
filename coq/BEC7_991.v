(* BEC7_991.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 991) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_991_00 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RD_1LE0RD_0LA0LF_1LG0LF_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_991_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LE1LA_1RC1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_991_02 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_0LA0RD_1LF1LF_1RC0LG_0LF0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_991_03 : ~halts (TM_from_str "1RB1LE_1LC---_0RC0RD_1LA1RD_1RF0LF_1LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_991_04 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RC1RD_0LG0LA_1LF1RE_1LA0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_991_05 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1RA_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD1LA_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_991_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_1LA0LE_1LD0LF_0LD0RF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_991_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LE0RF_1LA0LD_0LG0RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_991_08 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RC_0LE1LB_1LG1RF_0LA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_991_09 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD1RF_0LE0LB_1LB1LA_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_991_10 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LD_0LE1LD_1RA0LA_1LG---_1RC0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_991_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_0LE1LG_1RC1LE_1LA---_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_991_12 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1LC_1LE0RD_0LB0LA_---0LG_1RD1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_991_13 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RB_1RE1LC_1LF1LG_1LA0LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=001 *)
Lemma bec7_991_14 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RE_1LA0LD_1RB0RB_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LE_1RA0RD_1LB0LB_0RG0RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_991_15 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1RB_1RE0LE_1LF1LD_1LA1RD_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_991_16 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_1RB1LE_0RB0LF_1LG0LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_991_17 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RG_1LB1RC_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD0LG_1RB1LC_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_991_18 : ~halts (TM_from_str "1RB1LG_0LC0RB_1LF1LD_1LE0RA_0LC1RA_1RD---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_991_19 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE0RC_0LF1RG_1RC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_991_20 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1RC0LE_1LF1RG_1RB---_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_991_21 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LD_0LG1LF_0LD---_1LA0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_991_22 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LF_1RC1LC_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_991_23 : ~halts (TM_from_str "1RB1LG_1LC---_0LG1RD_1RE1LD_1RF0RE_0LF1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_991_24 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RD0LC_0RD1RE_1LE1LF_0LA0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
