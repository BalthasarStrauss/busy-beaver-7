(* BEC7_1234.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1234) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1234_00 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LE_0LC0LG_1LA---_0RB0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1234_01 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD0LD_1LC0LE_1LF0LF_1RA1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1234_02 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LB_1LE0LC_1LF1LC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1234_03 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LD_1LE0LD_1LF1LC_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1234_04 : ~halts (TM_from_str "1RB0RA_1LB1LC_1LD1RC_0LE0LG_1LF---_1RA1LF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1234_05 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LB0RG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1234_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LD1LC_1RE1LD_1LF1RF_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_1234_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0LE1RC_0LF0RB_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1234_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0RB1RE_1RE1LF_---1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1234_09 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LE1LD_0LB1LF_1RA1LB_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1234_10 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE0RC_1LC0LG_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1234_11 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_1RC0LE_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1234_12 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RE1LD_0LB0LG_1RA1LE_1LD0LE_---0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1234_13 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LE1LD_0LB0LB_1RF---_1RA1LF_0LD1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1234_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE0RA_0RF1LG_1RA1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE0LA_0LF1RG_1LA1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=001 *)
Lemma bec7_1234_15 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LD0LB_0RE1LG_1LF1LE_1RA1LC_---0LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat C A A [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1234_16 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RF0LD_1LE---_1LB0RB_1RA1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1234_17 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD1LC_1LE1LG_1RA1LE_1RB0LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1234_18 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0RA_1RE1LD_1LF0LE_1RG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1234_19 : ~halts (TM_from_str "1RB0RA_1RC0RB_0LD1LC_1RA1LE_1LF1LC_0LG---_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1234_20 : ~halts (TM_from_str "1RB0RA_1RC0RC_0LD0RG_1RA1LE_1LD0LF_1LD0LC_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1234_21 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD1RA_0LE0RD_0LG1LB_---0LD_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1234_22 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0RF1LE_1LD0LE_1LA0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_0LF1RE_1RD0RE_1RA0LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1234_23 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_1RG0LF_---0RB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1234_24 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD---_1LE1RD_0LF0LE_1RA1LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD---_1RE1LD_0RF0RE_1LA1RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
