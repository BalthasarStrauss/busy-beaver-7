(* BEC7_1606.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1606) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1606_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1RD_1LF1LE_---0RF_1LG0LD_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1606_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE1RG_1LF1RC_1LC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE1LG_1RF1LC_1RC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1606_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_0LG0LA_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1606_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RB1LD_1LE0LF_1RC---_1LG0LF_1LC1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1606_04 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LG1LD_1RE0LE_0RF1LE_---0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1606_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LF1LD_0LE0LF_1RC---_1RA0LC_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1606_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD1RC_0RE0LD_1LC1RF_---0RB_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD1LC_0LE0RD_1RC1LF_---0LB_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1606_07 : ~halts (TM_from_str "1RB0RA_1RC1LF_0LD1LE_0LF0LC_1LD1RA_1LB0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1606_08 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD0RA_0LE0LB_0LB---_1LG0LC_1LB1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1606_09 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_0RF0LE_---1LC_0LG0LF_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_1606_10 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0RF1LE_1LD0LE_1LA0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_0LF1RE_1RD0RE_1RA0LC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1606_11 : ~halts (TM_from_str "1RB0RA_1RC1RC_0LD0RA_1LG0LE_1LG1LF_0LG---_1RC1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat D A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1606_12 : ~halts (TM_from_str "1RB0RA_1RC1RD_0LB0RG_0LD0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1606_13 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD1RG_1RF0LE_1RA1LF_1LE0LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1606_14 : ~halts (TM_from_str "1RB0RB_0LC0RA_0LD1LC_1RA1LE_1RG0LF_1LD0LE_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1606_15 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RA1LB_0RA0LE_---1LF_1RG0LF_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1606_16 : ~halts (TM_from_str "1RB0RB_0RC0RA_1RD0RG_1LE1RD_0LF0LE_0RA1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LA_1LD0LG_1RE1LD_0RF0RE_0LA1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1606_17 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD---_1RE0RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD---_1LE0LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1606_18 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA0LE_1LG0LF_1RA0RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1606_19 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE1LD_0LE1LD_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1606_20 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RD0LC_0RE1RD_1LB1RA_1RF0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_1LD0RC_0LE1LD_1RB1LA_1LF0LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1606_21 : ~halts (TM_from_str "1RB0RC_0LA1RG_1LD1RC_1LE0LD_0RE1RF_0RG1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LG_1RD1LC_1RE0RD_0LE1LF_0LG1LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1606_22 : ~halts (TM_from_str "1RB0RC_0LC1RE_0RA1LD_1RB1LD_1RA0LF_1LE1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1606_23 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RB1LD_1LC0LF_0RG0RA_0RB0LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1606_24 : ~halts (TM_from_str "1RB0RC_0RC1LA_1RD1RG_0RE---_1LF0RB_0LB0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1LD1LG_0LE---_1RF0LB_0RB0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
