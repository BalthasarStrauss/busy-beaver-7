(* BEC7_272.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 272) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_272_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RA1LE_1LA1LF_1RE1RA_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_272_01 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA1LF_1LA---_1LA1LC") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_272_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LB_0RD0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_272_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LG0LF_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_272_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_0RG0LF_1RC0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_272_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA1LF_0RF0LA_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_272_06 : ~halts (TM_from_str "1RB0LG_1RC1LE_0LD0RC_1RA0LB_1LB0LF_1LB0LA_---1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_272_07 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD---_1LE0RD_0LB1LE_0LA1LG_1LE0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_272_08 : ~halts (TM_from_str "1RB0LG_1RC1RG_0RD1RB_1RE---_1LF1RE_0LA0LF_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LG_0LD1LB_1LE---_1RF1LE_0RA0RF_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_272_09 : ~halts (TM_from_str "1RB0RA_0LB0LC_1RD0RE_1LE---_1LG0LF_1LE0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_272_10 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LD_1LF0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_272_11 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LF1LD_0LE0RG_1LC0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_272_12 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LG0RF_1RA---_1LD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_272_13 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1LE---_1RA1LE_0LG0RE_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_272_14 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0LG0RE_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_272_15 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LB_1RA1LE_0LG0RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_272_16 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LG_1RA1LE_1RA0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_272_17 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_0RE---_1RF1LE_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_272_18 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_0RB0LC_1LG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_272_19 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD0LC_1LE0LD_1LF0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_272_20 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE0LD_0RB1LE_1RA0LF_1LC0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_272_21 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE0LB_0LF1LF_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_272_22 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1LE1RG_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_272_23 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_0RG1RC_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_272_24 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1RA_1LB1RC_1LF0LG_---0LA_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD1LA_1RB1LC_1RF0RG_---0RA_1RE0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E A [0;1] [0;1] [0;1] [1;1] 5000%N. Qed.
