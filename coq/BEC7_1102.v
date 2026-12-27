(* BEC7_1102.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1102) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1102_00 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD1LE_1LE---_1LF0LC_1RG0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=10 d1=011 *)
Lemma bec7_1102_01 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD0LF_0LE1LF_1RA0LB_1RG1LC_0LF---") c0.
Proof. solve_bec7_vm 1000%N 2%nat C A B [1;0] [1;0] [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1102_02 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD0LG_0LE---_1LF0LF_1RA1LE_1LC0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1102_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RG0LD_0RE---_1LF1LG_0LB0RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1102_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_1RE---_1LF1RB_1LE0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1102_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA1LG_0RF1RB_0RD0RC_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1102_06 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_0LE0LB_1LF0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1102_07 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LG1LD_1LE0LE_0RF1LE_---0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1102_08 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RF1LD_0LE0LG_1LB---_1RA1LF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1102_09 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RB_1LE0RD_0LE1LF_1LG1RA_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD0LB_1RE0LD_0RE1RF_1RG1LA_1LF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1102_10 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD1RB_0LG0LE_---1LF_1LD0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1102_11 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0RB0LE_1LG0LF_1RD---_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1102_12 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0RB0LE_1LG1LF_0LC---_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1102_13 : ~halts (TM_from_str "1RB0RA_1RC1LG_0RD0RA_0LE0RD_0LF---_0LB1RG_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1102_14 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LF_0LF1LE_---0RF_1LG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1102_15 : ~halts (TM_from_str "1RB0RA_1RC1RB_0LD0LG_1LF1LE_---0LC_1RB0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1102_16 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LD1LC_1RE1LF_1RB1RB_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1102_17 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LD0LC_1LE0LG_1LF1LG_1RB1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1102_18 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD1LG_1LE1RD_0RF0LE_1LD1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LG_1RD1RG_1RE1LD_0LF0RE_1RD1LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1102_19 : ~halts (TM_from_str "1RB0RC_0LA0RA_1RD0LC_0RE1RD_1LF1RG_1LC1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1LD0RC_0LE1LD_1RF1LG_1RC1RA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1102_20 : ~halts (TM_from_str "1RB0RC_0LC0RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1102_21 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF0RC_0LG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF0LC_0RG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1102_22 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LC_0RE1RD_1LF1RF_1LC1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RC_0LE1LD_1RF1LF_1RC1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1102_23 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RG1LD_1LE0LG_1LA1LF_0LD0RB_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1102_24 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LF1LD_1RD0RE_---0RF_1RG0LF_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RF1RD_1LD0LE_---0LF_1LG0RF_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.
