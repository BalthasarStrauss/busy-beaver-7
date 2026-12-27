(* BEC7_1668.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1668) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1668_00 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RC1LD_1LE0LF_1RF---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1101 *)
Lemma bec7_1668_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LC0LD_0LE1LB_1RF0LC_1RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RC0RD_0RE1RB_1LF0RC_1LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1;1;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1668_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LB0LG_1RA1LE_1LD0LE_---0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1668_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LC0LG_1RA1LE_---0LE_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1668_04 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE1LD_0LC0LF_0LF---_1RA0RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1668_05 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LF1LD_0LE0LF_1RC---_1RA0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1668_06 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LF1LD_1RE0LE_---0LF_1LG0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1668_07 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LG1LD_1RE0LE_0RF1LE_---0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1668_08 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_1RF0LE_---1LC_0LF0LG_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1668_09 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_1LF1RC_1LG1LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1668_10 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_1LG0LF_---0RB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1668_11 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LA_1LE1RC_1RB0LF_1LD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD0RA_1RE1LC_1LB0RF_1RD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1668_12 : ~halts (TM_from_str "1RB0RB_1LB1RC_1RA0LD_---0LE_0LF1LC_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1668_13 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA0LE_1LG1RF_1LF0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1668_14 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RE0LD_1RA0LC_0RF0RF_1LA1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LE0RD_1LA0RC_0LF0LF_1RA1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1668_15 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE0LE_0RG0RF_1RE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE0RE_0LG0LF_1LE0LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1668_16 : ~halts (TM_from_str "1RB0RB_1LC1RD_1RD1LB_---0LE_0LF1LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_1668_17 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0RA_1LE1RA_1LF0LE_1RC1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1LD0LA_1RE1LA_1RF0RE_1LC1RG_0RB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1668_18 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LF_0LE1LD_1RA0LD_---1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1668_19 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LG_---1LE_0LF1LE_1RA0LE_1RA1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1668_20 : ~halts (TM_from_str "1RB0RB_1RC0RB_0LC1LD_0LE1LD_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1668_21 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD0RG_1LE1RD_0RF0LE_1LD1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LG_1RD0LG_1RE1LD_0LF0RE_1RD1LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=0001 *)
Lemma bec7_1668_22 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD0RA_1LE1RA_1LC1LF_---1RG_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD0LA_1RE1LA_1RC1RF_---1LG_1RB0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A G G (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1668_23 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF0RC_---1RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF0LC_---1LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1668_24 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LA0LC_1LG0RE_1RF1RD_0RD---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RA0RC_1RG0LE_1LF1LD_0LD---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
