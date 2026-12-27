(* BEC7_299.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 299) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_299_00 : ~halts (TM_from_str "1RB1LE_0LC---_1LD1RC_1LA0LE_1LF1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_299_01 : ~halts (TM_from_str "1RB1LE_0LC1RG_1LD0RB_1LE---_0LF0LE_1LA1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_299_02 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1LC_0LA0RD_1LF---_1LC0LG_0LB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_299_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD1RG_1LE---_1LA1LF_0LC0LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G C [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_299_04 : ~halts (TM_from_str "1RB1LE_1LC---_0LE1LD_1LC0LB_1RF0LE_0RF0RG_0LA0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_299_05 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LC0LD_1LE0RF_1RF1LA_---0RA_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RC0RD_1RE0LF_1LF1RA_---0LA_0LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_299_06 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD1LC_1RA---_1LF0LE_1LA1LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_299_07 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RC_1LD0LE_1LF0LF_1RC1RG_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_299_08 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1LD_1LF1RD_0LG---_0LE1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=00 d1=1 *)
Lemma bec7_299_09 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD0RC_0LD0RA_1LF---_1LB1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD0LC_0RD0LA_1RF---_1RB1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_299_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1LD_0LE1RE_0LA1LF_---1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_299_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LD1LG_0LF1RE_1LF---_0LA1LC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_299_12 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB0RG_0LF1LF_0LA1LE_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_299_13 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0LF_0LB1LA_0RD---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_299_14 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LE---_1RG0LF_0RE1LA_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_299_15 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RC_0LA0RC_0LG0LF_1LB0RE_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_299_16 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_1LE0LF_1RC---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_299_17 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LE1LD_1LB0RA_0RF1LD_1LA---_1RC0RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_299_18 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA0RB_1LG0LA_0LA---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_299_19 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA1LD_1LA1LD_1RB0RE_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_299_20 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD1LG_0LE0RD_0LA1LF_1LB---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_299_21 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD0RB_1LE1RC_0RE1RA_1LE0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD0LB_1RE1LC_0LE1LA_1RE0RF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_299_22 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_1RE1LC_1RA1LA_1RC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_299_23 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE1LA_0RB1RE_1RB0LG_1LC---_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_299_24 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RD1LC_1RE0RD_0LF0LB_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
