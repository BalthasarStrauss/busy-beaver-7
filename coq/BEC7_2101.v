(* BEC7_2101.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2101) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2101_00 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_1LA0LF_1RC0LG_1LC---_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2101_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LF1LD_0RB1RA_1LA0RF_0LG---_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2101_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_0LE1LB_1LA0LG_0RB1RA_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2101_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_0LE1LB_1LA0RG_0RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2101_04 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LC_1RE1LG_1RB0RF_1RA---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RC_1LE1RG_1LB0LF_1LA---_1RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2101_05 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_0RB---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2101_06 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_1RF---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2101_07 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RF0RD_0LE0RD_1RC---_0LG0RB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2101_08 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1LE---_0LA1LD_0LG1RF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2101_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD---_1RE1RG_1LA0RD_0LA1LE_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD---_1LE1LG_1RA0LD_0RA1RE_1LE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2101_10 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD1LC_1RE1LD_0LA0RE_0LB1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2101_11 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LD0RC_0RE1LA_1RC1LE_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_2101_12 : ~halts (TM_from_str "1RB0LF_1LC---_1LD1RD_1LF1RE_0RD1RG_0LA0RC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1RD1LD_1RF1LE_0LD1LG_0RA0LC_0RD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A F [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2101_13 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1RE_0LA---_1LD0LG_1RA0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2101_14 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE1LA_0LC0RD_1RD1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2101_15 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RG_1RE0RG_1LA0RB_0LA0LC_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LG_1LE0LG_1RA0LB_0RA0RC_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F A [0] [0] [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2101_16 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RC_1RD1LE_1RG0LA_0LB0RF_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2101_17 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RC_1LA0LD_1RA0RF_0RG0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LC_1RA0RD_1LA0LF_0LG0RD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2101_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF1LC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2101_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_1LG1LA_1LC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2101_20 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1RC1LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_2101_21 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LB_1LB1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C D [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2101_22 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LD1LE_1RD0LA_0LG1LA_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2101_23 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LF1LD_1RE1LD_0RB0RE_0LA---_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2101_24 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1RE1LA_1RF1LF_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.
