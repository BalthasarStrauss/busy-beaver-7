(* BEC7_003.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_003_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_1RC1LE_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_003_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RD_0LB1LE_0LF1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_003_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RE_1LE0LF_1LD0LG_1RC1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_003_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1RG1LE_0LC0RF_0RG0RB_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_003_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LA_1RE1LD_1LE0LF_1RB1LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_003_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LA1LE_0LG0LF_1LD---_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_003_06 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RF1RD_1LE1RD_1LC0LE_1RA1RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0LF1LD_1RE1LD_1RC0RE_1LA1LC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_003_07 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LD1RC_1LE0LD_1RA0RG_---1RG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_1RD1LC_1RE0RD_1LA0LG_---1LG_0LE0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_003_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LG_1LA0LC_1RC0RF_1RE0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=00 d1=1 *)
Lemma bec7_003_09 : ~halts (TM_from_str "1RB1LC_0LB0LC_1RD1RG_0RE1LE_1RF1RE_1LA---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0RC_1LD1LG_0LE1RE_1LF1LE_1RA---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G B B [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_003_10 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD---_1RE1LD_1LD1RB_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_003_11 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD---_0RE1LD_1LA1LF_1RG0LF_0RG1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_003_12 : ~halts (TM_from_str "1RB1LC_1LC1RA_0LD0LC_1RE0RA_1RF1RG_0RG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LA_0RD0RC_1LE0LA_1LF1LG_0LG---_1RD1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_003_13 : ~halts (TM_from_str "1RB1LC_1LC1RA_1LD0LC_0RE1RG_0RF1RD_1LA1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LA_1RD0RC_0LE1LG_0LF1LD_1RA1LE_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_003_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LC_0LF1LG_0RA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_003_15 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_1LB1LA_0LB0LE_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_003_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0RE_0LF1LE_1LG0LD_1LA0LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_003_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1LF1RD_1LB1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_003_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1RB0LF_1LG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_003_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF0RF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_003_20 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RE_---1LC_0RC1RF_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_003_21 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RF0LE_1RG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LF0RE_1LG---_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_003_22 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RC_1LA0LG_0LF1LF_0RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_003_23 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_0LA0RD_1LF0RF_1LC0LG_1LE0LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_003_24 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD1RC_1LA---_1RB1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1LD1LC_1RA---_1LB1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
