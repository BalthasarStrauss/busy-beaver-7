(* BEC7_790.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 790) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_790_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1LF0LG_1LB0LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_790_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LF0LE_1RD---_1LA0LG_0RB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_790_02 : ~halts (TM_from_str "1RB1LD_1RC1LF_1RD0RC_1LA1RE_---1RF_1LA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_790_03 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RG1RF_1RB0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LG1LF_1LB0RB_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_790_04 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_1RG1RF_1RB0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_1LG1LF_1LB0LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_790_05 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA1RD_1RC0RD_0LE0LF_0RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA1LD_1LC0LD_0RE0RF_0LA1RG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_790_06 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RD0RC_1LA0LG_0LF---_0RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_790_07 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD1LC_0LA0RD_1LF---_1RC0LG_0LB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_790_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA0RB_1RA1LE_0LA1LF_0LA0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_790_09 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD0RF_0LB1RF_0LA0LE_0RC0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C D [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_790_10 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RD0LC_0LE1RF_1LB0RG_1RE1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LD0RC_0RE1LF_1RB0LG_1LE1LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1000 *)
Lemma bec7_790_11 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RB_0LF0LA_1LD0LG_1RC0RA_---0LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;1;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_790_12 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RF_1RE0LD_1LA0RB_1RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LF_1LE0RD_1RA0LB_1LA0RG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_790_13 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RC_0LF0LD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_790_14 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LD_0LE1LD_1RA0LA_1LE1LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_790_15 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RG1LD_1LE0LF_1RC0LG_1LA0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_790_16 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1LB_1LE1LC_1LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_790_17 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1LA0LG_0RE0RA_0LB1RC_1RB0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_790_18 : ~halts (TM_from_str "1RB1LF_0RC1RB_0LD---_0LE0LD_1RG1RF_1LA0RE_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_0RD---_0RE0RD_1LG1LF_1RA0LE_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_790_19 : ~halts (TM_from_str "1RB1LF_1LC---_1RD0LC_0RD1RE_1LA1LC_0LG1RF_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_790_20 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LC1LD_0RE1LA_0RG1RD_1RB---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RC1RD_0LE1RA_0LG1LD_1LB---_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_790_21 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0LC1RF_1RG0RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0RC1LF_1LG0LB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_790_22 : ~halts (TM_from_str "1RB1LF_1LC1RD_---1LD_1RE0RD_0RF0RB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_---1RD_1LE0LD_0LF0LB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_790_23 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RB_1LG0LE_1LD0LF_1LA0LA_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_790_24 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD1LC_1LE0RD_0LB0LA_---0LG_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
