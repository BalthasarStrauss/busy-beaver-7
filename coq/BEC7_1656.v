(* BEC7_1656.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1656) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1656_00 : ~halts (TM_from_str "1RB1LD_0LC1LE_1LD0LD_1LA0LC_1LB1RF_---0RG_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1656_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_1RG0RF_0LE0RF_0LC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1656_02 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RD1LB_1LF0RE_1RC0RE_0LB0LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1656_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA0RF_1RF1LE_0LB---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1656_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RF_1LA0LE_0LD0LG_1RB1RE_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1656_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_0LF0LG_0RG1LC_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1656_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_0RC0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1656_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RD0LE_1LF1LG_1LB1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1656_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RE0LE_1LB0LF_0LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1656_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LC0LE_0LF0LG_1RA---_1RD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1656_10 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_---1LE_0LF1LG_1LB0LE_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1656_11 : ~halts (TM_from_str "1RB1LE_0LC0RB_0RE1RD_0LE1LG_0LF1LE_1RA0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1656_12 : ~halts (TM_from_str "1RB1LE_0LC1LF_0RC1RD_1LA0LG_1LA0LD_1RC0LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1656_13 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_1LF0LE_0RF0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1656_14 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RD_1LE0RD_0LA1RF_1LB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1656_15 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD1LC_0LA0RD_1LF---_1LC0LG_0LB1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1656_16 : ~halts (TM_from_str "1RB1LE_0RC0LC_1RD1LF_0LA0RD_1RB---_1LC0LG_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1656_17 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1RE0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1LE0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1656_18 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_1LA0LD_0RF0LD_1LC0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LB_1RA0RD_0LF0RD_1RC0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1656_19 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LA_1RF0LG_1RC0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1656_20 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_1RB1RE_1LF0LG_1LA0LA_---0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1656_21 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1LD_1LF1LD_0LG1LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1656_22 : ~halts (TM_from_str "1RB1LE_1RC1RC_0RD0RE_0RE---_1LF0RG_1LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_0LD0LE_0LE---_1RF0LG_1RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_1656_23 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LC0LD_1RD1RA_1LF0RB_---0LG_1LA0LB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G B (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1656_24 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RC_0LE1LB_1LG1RF_0LA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
