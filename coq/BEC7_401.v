(* BEC7_401.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 401) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_401_00 : ~halts (TM_from_str "1RB1LB_1RC---_0RD0LD_1RE1LF_0LA0RE_1LD0LG_0LC0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_401_01 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RE0LD_1RF---_1LG0RA_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LE0RD_1LF---_1RG0LA_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_401_02 : ~halts (TM_from_str "1RB1LB_1RC1LB_0LD0RC_0RB1LE_0LF0RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_401_03 : ~halts (TM_from_str "1RB1LB_1RC1LD_0LA0RC_0RE1LF_---0LF_1LG0LE_0RA1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_401_04 : ~halts (TM_from_str "1RB1LB_1RC1LE_0LD1LC_1RE0LA_1RF0LG_0RB0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_401_05 : ~halts (TM_from_str "1RB1LB_1RC1RF_0RD1RE_0RE---_1LB0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LF_0LD1LE_0LE---_1RB0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_401_06 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD0LC_0LE1LC_0RA---_1LA1RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LF_1RD0RC_0RE1RC_0LA---_1RA1LG_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_401_07 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD1RC_1LA0LF_0RF0RE_0LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_401_08 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD---_1RE1LA_1LF1LE_1RB0LE_0RB1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_401_09 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RD---_1RE1LD_0RF0RE_1LG1RF_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_401_10 : ~halts (TM_from_str "1RB1LC_0LA1LF_0LD0LE_0LE---_1RA1LD_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_401_11 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LC_1LE0LG_1RF1LE_0RB0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_401_12 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LG_1LE0LA_1RF1LE_0RB0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_401_13 : ~halts (TM_from_str "1RB1LC_0LC---_1LE0RD_0RC1RG_1RF1LA_1LG1LF_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_401_14 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1RG_1LE---_1RA0LF_1RA1LD_0LE1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_401_15 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0RC_1LA1LF_1RC1LG_1LG---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_401_16 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0LD_0LF1LE_---1LD_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_401_17 : ~halts (TM_from_str "1RB1LC_1LA1RC_0LD1LG_1LE---_1RF1LD_0RF1RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_401_18 : ~halts (TM_from_str "1RB1LC_1LB1RA_---1LD_1RD1RE_0RA0RF_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_---1RD_1LD1LE_0LA0LF_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_401_19 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_401_20 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LD_0LE1LD_1RA0LF_---1LG_1RF1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_401_21 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD---_1LA0RE_0RF1RD_1LG0RF_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD---_1RA0LE_0LF1LD_1RG0LF_0RG1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_401_22 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LC1LD_1RD1RE_0RF0RB_1LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RC1RD_1LD1LE_0LF0LB_1RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_401_23 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RF_1LA1LE_0LA---_0RC0RD_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_401_24 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LC_0LF1LG_1LB---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
