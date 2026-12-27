(* BEC7_478.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 478) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_478_00 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD---_1RE1RD_1LA0RG_0LB0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD---_1LE1LD_1RA0LG_0RB0RB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_478_01 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RE_0LB0LA_---1LF_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_478_02 : ~halts (TM_from_str "1RB1LC_0LA0LB_0RD0RE_1RF1RE_1RC0LG_1LG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0LD0LE_1LF1LE_1LC0RG_1RG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_478_03 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LC_1LE0LG_1RF1LE_0RB0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_478_04 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RA1LD_0LE0LA_1RF---_1LG0RB_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_478_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LF_1RE1RD_1LF0RA_---1LG_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RF_1LE1LD_1RF0LA_---1RG_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_478_06 : ~halts (TM_from_str "1RB1LC_1LC1LD_1LF1LA_1RE0LD_0RE0RB_0LG0LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_478_07 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0LA_1RE1LD_1LF0RE_1RG1RA_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_478_08 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD---_1LA0RE_0RF1RD_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD---_1RA0LE_0LF1LD_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_478_09 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RE_0LG1LC_0RC0LF_1LB0RD_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_478_10 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA0RC_1RC1LE_0LF---_1LG0LG_0RA1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_478_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0RE_1RB1LE_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_478_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG0RF_1RG---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG0LF_1LG---_1RD0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_478_13 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0RB_0LE1RF_0LA1LE_0RD0RG_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_478_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LB0LF_0LG1LE_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_478_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---1LE_0LF1RB_0RB0LG_1LC0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_478_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LB0LE_1RF0LG_0LG1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_478_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1LF1LG_1LD1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_478_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1LF1LG_0RA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_478_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LE1RD_1RB0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_478_20 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD1RF_1LB1LA_0LD0LB_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_478_21 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LD1LC_1RE1LG_1LA0LC_1LE0RB_---1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_478_22 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_0RA1RG_1LB1RE_---0RG_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD1LF_0LA1LG_1RB1LE_---0LG_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_478_23 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD0RB_1LD0LE_0LA1LE_0RG1LC_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=0001 *)
Lemma bec7_478_24 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RE1LA_0RA0RB_1LG0LF_0LE---_0LA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E D B [1] [0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.
