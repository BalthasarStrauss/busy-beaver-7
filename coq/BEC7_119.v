(* BEC7_119.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 119) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_119_00 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1LB0RG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_119_01 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RG1LF_1RE1RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_119_02 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD1LG_1LE---_1RC0LF_0LB0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_119_03 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD---_0RE0LA_1RF0RG_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD---_0LE0RA_1LF0LG_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_119_04 : ~halts (TM_from_str "1RB0RA_0RC0RB_1RD1RG_1LE1RD_0LF0LE_0RA1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LB_1LD1LG_1RE1LD_0RF0RE_0LA1RD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_119_05 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD---_1LE0LF_1RD0LD_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_119_06 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LG_1LE0LC_1LF1LC_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_119_07 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE0LD_1LG1LF_0LD0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_119_08 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD0LE_0LE---_1LF0LC_1LG1LB_1RF1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F A B [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_119_09 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD1LE_1LE---_0LF1LC_1RG0LG_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_119_10 : ~halts (TM_from_str "1RB0RA_1LC---_0LF0RD_1LG0RE_0LB1RA_0LD0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_119_11 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_0RG---_0RE1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_119_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0LB1RG_0LG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_119_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LE---_0RB0LG_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_119_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RB1LD_0LE1LG_0RB1LE_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_119_15 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RB1LD_0LE1LC_1LF1LC_0RE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_119_16 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_0RB1LD_1LF1RC_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_119_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_0RB1LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_119_18 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1RD_0LB1LE_---1LD_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_119_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LG1LD_0LE---_0LF1RE_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_119_20 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RC1LD_0LE1RD_0RB1LF_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_119_21 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LE1LE_0RB1LF_---1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_119_22 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE0LE_1LC1LG_1RA1LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_119_23 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LG1LD_1RE---_1LC0LF_0LE1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_119_24 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LD1RB_0LG1LE_0LF---_1RA1LF_1LG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
