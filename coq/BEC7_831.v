(* BEC7_831.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 831) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_831_00 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1LG0LF_0LD0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_831_01 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0RC_1RC0LF_0LE0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_831_02 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0LA_1LE0LC_1LG0LF_0LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_831_03 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1LC_1LE1LG_0LA0LF_1LD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_831_04 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LD_1LE0LD_1RF1LC_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_831_05 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LG_1LE0LC_1RF1LC_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_831_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1LF---_1RA1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_831_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1LG---_0RG0RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_831_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1LG---_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_831_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RG_0LF1RE_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_831_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RG_1LF1LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_831_11 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0LD_1LE0RG_0RB1LE_1RA1LF_1LC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_831_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1LD_0LE---_0RF0LD_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_831_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB1LE_1RA1LE_0LG0RG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_831_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_0LE1LB_1RF1LE_1LF1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_831_15 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0LC_1LB1RF_0RC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0RC_1RB1LF_0LC1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_831_16 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RE_1LB0RF_1RA1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LE_1RB0LF_1LA1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_831_17 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE0LE_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_831_18 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1LD_0LE---_1LB0LG_1RA1LF_1LB1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_831_19 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RG1LD_0LE0LB_1LF0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_831_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_0RB1LF_0LF---_1LG0LF_1LD1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_831_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_1RC0LE_1LC0LE_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_831_22 : ~halts (TM_from_str "1RB0RA_1LC1RB_---1LD_0LE0LG_1LF---_1RA1LF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_831_23 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_0LC0LF_1RA1LE_1RG1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1101 *)
Lemma bec7_831_24 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RB0LD_0LE1RE_0LC0RG_1RG0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LB0RD_0RE1LE_0RC0LG_1LG0LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1;0;1] [1;1;0;0] 5000%N. Qed.
