(* BEC7_1216.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1216) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1216_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_1LE---_1RF1LE_0RB1LA_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1216_01 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RA_0LE0LD_0RF1LC_1RG0RF_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LA_0RE0RD_0LF1RC_1LG0LF_0LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1216_02 : ~halts (TM_from_str "1RB0LG_1RC0LC_1RD1LG_0LE0RD_1RB0LF_---1LA_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1216_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_1LA0LE_0LD1LC_0LA0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LB_1RA0RE_0RD1RC_0RA0LB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1216_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA1LF_0LG---_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1216_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LC_0RD0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1216_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RG0LE_1LA1LF_0LD---_0RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1216_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_0RD1RE_0LE1LF_0LA0LD_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1216_08 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD0RB_1LA1LD_0LF0RE_1RB---_0LD1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_1216_09 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RE_0RD1LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1216_10 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LE1LD_0LC0LD_1RF0RG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1216_11 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0LE0LB_1LF1LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1216_12 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RE1LD_0LB---_1LF0LG_1RA1LF_1LE0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1216_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_0RB0LC_1RG0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1216_14 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE0LD_1LA0LE_1RF0LG_0RA0RF_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_1216_15 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_1LB1LC_1RA0RB_1LG0RE_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1216_16 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LD1LB_0LE0LD_1RA1LD_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1216_17 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LE1LD_0LC1LF_1RA1LC_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1216_18 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LA1LD_1LE1LD_1RB1LF_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1216_19 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RA1LD_1LE---_0LF0LG_0LG1LF_1RC1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1216_20 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD---_1RE1RD_1LF0RA_---1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD---_1LE1LD_1RF0LA_---1RB_0RB0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1216_21 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD0LB_1RE0RF_1LF0RA_---1LB_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD0RB_1LE0LF_1RF0LA_---1RB_0RB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1216_22 : ~halts (TM_from_str "1RB0RA_0RC0RB_0LD0RG_1LE0LE_1LD0LF_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1216_23 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LG_1LE0LD_1LF1LC_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1216_24 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD---_1LE0LF_1RG1LF_1RE0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
