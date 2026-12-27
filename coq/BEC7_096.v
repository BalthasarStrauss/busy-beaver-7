(* BEC7_096.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 96) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_096_00 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE1RD_0RB0RD_0LE0LA_---1RB_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1RE1LD_0LB0LD_0RE0RA_---1LB_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_096_01 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RC_0LE0LD_1RE0RF_1LD1RG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LC_0RE0RD_1LE0LF_1RD1LG_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_096_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0LA_0LE1LD_1RA0LD_1RB0RB_---0RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_096_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_096_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_0RG0LF_1LE0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_096_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RG1LE_---0LF_1LA0LG_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_096_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LB_1LD1LF_0LA---_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_096_07 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD1LF_0LB0RD_0LF1LE_1LC0LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_096_08 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1RF0RB_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_096_09 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1RE1LG_1LF---_1RC0LF_1LF1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_096_10 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LC0RF_1RG---_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_096_11 : ~halts (TM_from_str "1RB0RA_0LC0RE_0LD1LB_1RE0LG_1LF0LB_1RA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_096_12 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LF1LD_1RC0LE_0LD0LG_1RA1LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_096_13 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LF0LD_1RE0LC_1RC---_1RG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_096_14 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RG_0LF1RB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_096_15 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RG1LD_1RE1LB_0LF1LE_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_096_16 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1RE1RB_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_096_17 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE0RF_0LF1LB_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 1000%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_096_18 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LA1LD_0LE0LG_1LF0RB_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_096_19 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_0RE1LF_1LA0LD_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_096_20 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0LC0LF_1RE0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_096_21 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LF0LD_0RE0LA_1LB1LA_1LD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_096_22 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1LE0LC_1LF1LC_1RA1LG_1LD0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_096_23 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD---_1RE0RG_1LF0RA_1LA1LB_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD---_1LE0LG_1RF0LA_1RA1RB_0LF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_096_24 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LE_1RE---_1LF0LC_1LG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
