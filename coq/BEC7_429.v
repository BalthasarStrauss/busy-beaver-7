(* BEC7_429.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 429) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_429_00 : ~halts (TM_from_str "1RB---_0LB0LC_1LD1LG_0RE1LA_0LA1RF_1LD0RF_1LC1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_429_01 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RF_1RE1RG_1RA0RG_1LB0RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1LF_1LE1LG_1LA0LG_1RB0LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_429_02 : ~halts (TM_from_str "1RB---_0LC0LA_1LC1LD_1RE0LD_0RE1RF_1LG0RF_1LB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_429_03 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RD_0RF1RG_1LC1RF_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LD_0LF1LG_1RC1LF_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_429_04 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LB_0RE1RF_1LC0RG_0LF1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RB_1LD0RB_0LE1LF_1RC0LG_0RF1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_429_05 : ~halts (TM_from_str "1RB---_0LC1LF_1LA1RD_1RE0LB_0RC0RE_0LG0LG_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1RA1LD_1LE0RB_0LC0LE_0RG0RG_1RD1RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C F (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [0;1;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_429_06 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0LE_1LE1LD_0RG0LF_0LD1LC_1RA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_429_07 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LB1LE_0LF1LA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_429_08 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_429_09 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RD_1LE1RA_0LF0LE_0RA1RC_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LD_1RE1LA_0RF0RE_0LA1LC_0RD0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_429_10 : ~halts (TM_from_str "1RB---_1LC0LD_0RE1RD_1LF1RC_1LD0RG_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0LE1LD_1RF1LC_1RD0LG_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_429_11 : ~halts (TM_from_str "1RB---_1LC0RA_0RB1LD_1RE1RD_1LF1RE_1LG0LF_0RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LB1RD_1LE1LD_1RF1LE_1RG0RF_0LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_429_12 : ~halts (TM_from_str "1RB---_1LC0RA_0RF1RD_1LE1RD_0LC0LE_1RG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LF1LD_1RE1LD_0RC0RE_1LG0RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_429_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_1LG0LF_1RA0RA_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_429_14 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0RD_1LB1RD_0LF0LE_1LG0RB_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1;0] [0;0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_429_15 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_0RE0LD_0LF1RF_0RG0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_0LE0RD_0RF1LF_0LG0LA_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_429_16 : ~halts (TM_from_str "1RB---_1LC1LG_0RC1RD_1LE0RD_0LF1LF_1LF1LA_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_429_17 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_0LA1LG_1LC1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_429_18 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD1RE_0RA0RF_1LG0RF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD1LE_0LA0LF_1RG0LF_0RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_429_19 : ~halts (TM_from_str "1RB---_1LC1RA_1LC0RD_1LE1RD_1RF0LE_0LG0RC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RC0LD_1RE1LD_1LF0RE_0RG0LC_1RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_429_20 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0LE0RF_1RE0RF_1LD1RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0RE0LF_1LE0LF_1RD1LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_429_21 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0LC0RF_1RA0RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0RC0LF_1LA0LG_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_429_22 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1RE0RG_1LF0RD_1LA0LA_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1LE0LG_1RF0LD_1RA0RA_0LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_429_23 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RF_1RG1RF_0RG1LC_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LF_1LG1LF_0LG1RC_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_429_24 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_0RC1RE_1LF1RE_0LD0LF_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_0LC1LE_1RF1LE_0RD0RF_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
