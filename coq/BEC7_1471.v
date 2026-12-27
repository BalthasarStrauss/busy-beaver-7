(* BEC7_1471.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1471) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1471_00 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RA_1LB0RG_0LB0RF_1RD---_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LA_1RB0LG_0RB0LF_1LD---_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1471_01 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_0LE0LG_1RF0LE_0RF0RB_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1471_02 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LE_1LE1LF_1LA1LC_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1471_03 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RE_1LG1LE_1LF0LA_0LC---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1471_04 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1LE_0LE1RA_0LF1LA_1RB1LG_1LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1471_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LA1LD_1LA0RG_1RD1RF_0RD---_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_0RA1RD_1RA0LG_1LD1LF_0LD---_1LD1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1471_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LE_---0LC_1LA0RG_0LC1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RE_---0RC_1RA0LG_0RC1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1471_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LF0LD_1LA0RD_0RB1RB_1LG---_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1471_08 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RC1RA_1RB1LE_1LF1RE_1LD0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1471_09 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RF1RA_---1LE_1LB0LA_1LC1RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1471_10 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LD1LC_1RE1LG_1RB0RE_---1RA_1LD1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1471_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC0RF_0LG---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC0LF_0RG---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=11 *)
Lemma bec7_1471_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RF_1LC0LE_1LA1LE_0RG0RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F C [0;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1471_13 : ~halts (TM_from_str "1RB0LE_0LC1LB_0RD1LD_1LE1LA_1RF0LG_---1RG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1471_14 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RF1LD_1LE1LA_0LF0LG_1RG---_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1471_15 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LE0RE_1RB0LA_---1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RE0LE_1LB0RA_---1LG_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1471_16 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RB_1LA1RC_0RF0LE_0LG1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LB_1RA1LC_0LF0RE_0RG1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1471_17 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA1LE_1LG1LF_0RF0LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1471_18 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LF1LD_1RB0LG_0RB1LD_0LA---_1LD0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1471_19 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA0LD_1RE0LG_1LA1LE_0RB1RF_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1471_20 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1RC_1LA0RC_0LA1LD_---1LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1LC_1RA0LC_0RA1RD_---1RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1471_21 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RE0LD_1LB0LD_0RG0RF_0RG1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1LE0RD_1RB0RD_0LG0LF_0LG1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1471_22 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RG_1LE1RC_0LA0RF_1LD1RC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LG_1RE1LC_0RA0LF_1RD1LC_0RD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1471_23 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RA_1LA0RC_0LA0LF_1RG1RC_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LA_1RA0LC_0RA0RF_1LG1LC_1LG0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1471_24 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD0LE_1LD0RC_1LF---_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
