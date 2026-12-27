(* BEC7_1755.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1755) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1755_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE0LD_0LC0LA_1RA1LA_0RE1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE0RD_0RC0RA_1LA1RA_0LE1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1755_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1LE_0RF0LA_1LG1RE_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1755_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD1LC_1RA1RB_0RG1RA_1LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1755_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_1RD1LB_0RB1RA_1LA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1755_04 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RD0LC_0RD0RE_0RF1RE_0LG1LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1755_05 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LC_1LE1LG_0RB---_0RB1RF_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RC_1RE1RG_0LB---_0LB1LF_1LF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1755_06 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0LE0RD_1RC1LA_1LB0LG_1RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1755_07 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_0LF---_1LG1RG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1755_08 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1RC1LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1755_09 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RE_1RE1RD_1LA0RD_0LA1LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD0LE_1LE1LD_1RA0LD_0RA1RF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1755_10 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD0RA_1RF1RE_1RD0RC_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1RC_1LD0LA_1LF1LE_1LD0LC_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1755_11 : ~halts (TM_from_str "1RB0LG_0LC1LB_1LD1RC_1LE1LA_1RF1LE_0RC0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1755_12 : ~halts (TM_from_str "1RB0LG_0LC1RB_1LF1LD_1RE1LD_0RB0RE_0LA---_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1755_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RB_1LE1RD_0RF0LE_1RG0LE_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LB_1RE1LD_0LF0RE_1LG0RE_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1755_14 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LG_0LE---_1LC1LF_1LA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1755_15 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LG_1LE---_0LC0LF_1LA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1755_16 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1LA_0LE1LD_1RA0LF_1RC1LC_0LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1755_17 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA0LE_1LF0LF_1RA0RA_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1755_18 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RC1LD_1LE1LB_1LA---_0RB1RA_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1755_19 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LA1LC_1RF0RE_---0RD_0LG0RD_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C D E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1755_20 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0LE_1RF1LC_0LB0LE_1RG0RF_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1755_21 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB0LE_1RF1RE_1LA0LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1755_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RF1LE_1LA1LC_0RB---_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1755_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_1RF1LE_0LA0RD_0LD0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1755_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD1LE_1LA1RB_1RF0LE_0RF0RC_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
