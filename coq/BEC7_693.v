(* BEC7_693.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 693) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_693_00 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RG_1RG1LE_1LA---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_693_01 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RE_0LF1LC_0RC1RF_0LG---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_693_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LG_0LA0RE_0LF---_1LC---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_693_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LG_0LA1RE_0LF---_1LC0RE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_693_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG1RF_0LF0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG1LF_0RF0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_693_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RE_1LA0LA_1RC1LF_0LG0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_693_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1RB0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_693_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0RE_0LA1RE_1LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_693_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LF0LF_0RB1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_693_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1RB0LF_1LD1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_693_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LF0LG_1LG---_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_693_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RE0LE_1LF0LG_1LA---_0RA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_693_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1RC0LF_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_693_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RA0LE_1LA0LF_0LG1LE_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_693_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RE0LE_0RF0LG_1LD1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_693_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF1LC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_693_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0RC_0LA0RE_1RD1RF_1LG---_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_693_17 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_1LG0LE_1LF0LB_1RC1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_693_18 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LA0RC_0RF1LE_0RA1LG_---0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_693_19 : ~halts (TM_from_str "1RB1LD_1RC1RE_0RD0RG_1LA0LA_1LF0RE_0LF0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_0LD0LG_1RA0RA_1RF0LE_0RF0RD_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_693_20 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RB0LD_1LE1LG_1LA0LC_1RA0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_693_21 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_1LB0LF_0LE0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_693_22 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RA1LB_0RA0LE_1RF1LE_0LG0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_693_23 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RD_1LE0RD_0LA1RF_1LB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_693_24 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LE_1LC0LF_1LA---_1RG1LF_1LF0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1] [0] [0;1] [1;1] 5000%N. Qed.
