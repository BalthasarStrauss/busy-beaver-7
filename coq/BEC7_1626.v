(* BEC7_1626.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1626) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1626_00 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LC_1RE0LC_1RA0RF_0RE1RD_1RF0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1626_01 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD---_1RE0RB_1RF0LC_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0LD---_1LE0LB_1LF0RC_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1626_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1626_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE0RD_1LF0RD_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1626_04 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LD_1LF0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1626_05 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF0LD_0RE1LB_1RA1LE_1RE---_0LC0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=0101 *)
Lemma bec7_1626_06 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LE1LD_1LC0LG_1LA0RF_0RE0LD_0LD---") c0.
Proof. solve_bec7_vm 1000%N 0%nat D A A [1;1] [0;0] [0;1;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1626_07 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE0LD_1RC---_1RG0LF_1LE0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1626_08 : ~halts (TM_from_str "1RB0RA_0LC0RC_0LF1LD_0LE0LG_1RC0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1626_09 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RA1LD_1LE1RF_1RC0LE_0LE1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1626_10 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LD1LB_1RE1LF_1RC---_0LD1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1626_11 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LE1LD_0LC0LD_1RF---_1RA1LF_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1626_12 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RE1RD_0LE---_1RA1LF_1LG1LB_0LD1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1626_13 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0LF0LE_1LG---_1RG1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1626_14 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LE0RC_1LF0LC_1RA0RG_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1626_15 : ~halts (TM_from_str "1RB0RA_0LC1RG_0LD1LC_1RE1LF_1RA0RF_1RB0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1626_16 : ~halts (TM_from_str "1RB0RA_0LC1RG_0LE1LD_0LC0LF_1RA1LC_1RA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1626_17 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE0LC_1RG1LF_0LD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1626_18 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LB0LD_1LE---_1LF1LC_1RA1LF_0LD0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1626_19 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD---_1RE1RD_1LF0RA_0LG1LB_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD---_1LE1LD_1RF0LA_0RG1RB_0RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1626_20 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD0RC_1LE---_1LF0LC_1RG0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1626_21 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD0LE_0RC0LC_1LF---_1RG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1626_22 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LG_0RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1626_23 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF1LG_1RE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1626_24 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LA0LD_1LB0LC_0LC1RF_1RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1RA0RD_1RB0RC_0RC1LF_1LG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [1] [0] [0;1] [1;1] 5000%N. Qed.
