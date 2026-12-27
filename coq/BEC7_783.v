(* BEC7_783.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 783) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_783_00 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_1LF0LC_1LG0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_783_01 : ~halts (TM_from_str "1RB0RA_0LC0RB_1LF1LD_1LE1RA_1LB0LC_0RD1LG_---0LD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_783_02 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF1RB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_783_03 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RG_0LF1LF_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_783_04 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RE1RD_0LE---_1RA1LF_1RG1RB_0LD1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_783_05 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB0RD_1RB1LG_---0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_783_06 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RG1LD_1LE0LF_0LF0LD_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_783_07 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LD0LB_1LE---_1LF0LF_1RG1LE_0RE0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_783_08 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LF0RD_1LE1LD_0LB0RG_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_783_09 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG0LD_1LE0RB_0RB1LE_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_783_10 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LG1RF_0RD0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_783_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1LA_0RB1LE_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_783_12 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_0LF0LC_1LG---_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_783_13 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LC0LG_1RA1LE_---0LE_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_783_14 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RD1LB_1LF0LE_1LD---_1RA1LF_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_783_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1RE1LG_1RF0RE_---1LB_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1LE1RG_1LF0LE_---1RB_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_783_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LD_0RE0LC_1RF1RG_1LD1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RD_0LE0RC_1LF1LG_1RD1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_783_17 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LF1LD_0LE0LG_1LC0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_783_18 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RA_0LF0LE_1LC1LC_1LB0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_783_19 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0RB0LE_1LG1LF_0LC---_1LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_783_20 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1LD_1RG1LE_1LD0LF_1LD0LC_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_783_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_0RG1RF_1RD0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_0LG1LF_1LD0LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_783_22 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0RC_0LD0LE_1RF1LE_0RG1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD0LC_0RD0RE_1LF1RE_0LG1LA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_783_23 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1RD_1RC0RA_0LF1LA_0RC1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LE1LD_1LC0LA_0RF1RA_0LC1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_783_24 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1LE_0LE1LF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.
