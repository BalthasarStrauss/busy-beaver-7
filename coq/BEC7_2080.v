(* BEC7_2080.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2080) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2080_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_1LB0LE_0LF0LD_0RC0RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2080_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RF_1LA0RC_0LB1LD_0LB---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LF_1RA0LC_0RB1RD_0RB---_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2080_02 : ~halts (TM_from_str "1RB0LF_0LB0RC_1LD---_1RE1LD_0LF0RE_1LA0LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2080_03 : ~halts (TM_from_str "1RB0LF_0LB1LC_1RD1LC_1RE0RD_0LF0RD_1LA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2080_04 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE1LB_1RC---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2080_05 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD1LD_0LE1LA_1RF---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2080_06 : ~halts (TM_from_str "1RB0LF_0LC1RE_---0LD_1LA1LD_1LA0RE_0LD1LG_1LD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2080_07 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD---_1RE0RG_1LF0RE_0RA1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD---_1LE0LG_1RF0LE_0LA1RB_0RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_2080_08 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RF1LD_0LE0LA_0RC0RA_1LG0RF_0RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2080_09 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RA1LD_0LE---_1LC0LD_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2080_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1LE_1RA0RF_1RB0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2080_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA1LD_0RE1LG_0RB1RA_1LA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2080_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA1LD_0LE1LB_0RC---_1LA1LF_0RB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2080_13 : ~halts (TM_from_str "1RB0LF_1LC1LA_0LB1LD_1RE1LD_1RC0RE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2080_14 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RE0LD_1LB0LD_0LB0RF_1RA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LE0RD_1RB0RD_0RB0LF_1LA1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2080_15 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1RD_1RG0LB_1LA0RE_0LG1LD_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2080_16 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RD1LC_0LE0RD_1RC1LA_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2080_17 : ~halts (TM_from_str "1RB0LF_1RC1LA_0LD0RF_1LF1RE_0RD1RG_0LA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0RD0LF_1RF1LE_0LD1LG_0RA1RB_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2080_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LC_1LA1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2080_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LG0RA_1LA---_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_2080_20 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RF1RE_1LA0LE_0LG1LE_---1RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_2080_21 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RG1RE_1LA0LE_---1LE_0LG1RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2080_22 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LG_1RF0LB_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2080_23 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD1RE_1RE1RC_1LA0RD_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD1LE_1LE1LC_1RA0LD_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2080_24 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_1RD---_0RB1RA_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
