(* BEC7_634.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 634) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_634_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LE---_0RB0LG_1RA1LF_1RA1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_634_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB0LG_1RA1LE_1LG0RE_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_634_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1RD_0LB1LD_1RA1LE_0LG0RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_634_03 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE0LD_0RA0LG_1LE0LF_1RA1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_634_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_1LE---_1RE1LF_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_634_05 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE1LD_1LA---_0LF0RB_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_634_06 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_0LE---_0LF0LE_0RB0LA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_634_07 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LG0LD_0LE1LB_0LF---_0RC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_634_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LB_1LE0LE_1LF0LG_1RC1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A B [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_634_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1RD_1RB0LE_---1LF_1LG0LD_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_634_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LF_0LF---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_634_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LC_1RG1LE_---0LF_1LD0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_634_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LB_0LE1LD_1RF1RG_1RA---_1LC0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_634_13 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RC_0LF1LE_---1LC_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_634_14 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RD_0RF1LE_1LD0LE_1LG0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LD_0LF1RE_1RD0RE_1RG0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_634_15 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LE0LD_0LE1LB_0LF0LG_1RA---_1LE0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_634_16 : ~halts (TM_from_str "1RB0RB_1LC1LF_0RF1RD_1LE1RD_0LC0LE_1RG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_0LF1LD_1RE1LD_0RC0RE_1LG1LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_634_17 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RB_0RC1LE_0LE0LF_1LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LB_0LC1RE_0RE0RF_1RD0RG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_634_18 : ~halts (TM_from_str "1RB0RB_1RC0RG_0RD1RF_0LE---_0RF0LE_1LG1RC_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LG_0LD1LF_0RE---_0LF0RE_1RG1LC_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_634_19 : ~halts (TM_from_str "1RB0RC_0LC1LF_1LD0RD_1RE0LD_0RB1RG_1LE---_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RF_1RD0LD_1LE0RD_0LB1LG_1RE---_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_634_20 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1RF_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1LF_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_634_21 : ~halts (TM_from_str "1RB0RC_1LC1RF_0RA1RD_1RA0LE_1LD1LE_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_634_22 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RC_1RG1RE_1LF0RE_0LF0LD_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LC_1LG1LE_1RF0LE_0RF0RD_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_634_23 : ~halts (TM_from_str "1RB0RC_1RC0RE_0LC0LD_1RA1LD_1RF1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LE_0RC0RD_1LA1RD_1LF1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_634_24 : ~halts (TM_from_str "1RB0RD_0LC1RE_0RD1LC_0RA1LA_1RA0LF_1LE1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
