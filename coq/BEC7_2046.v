(* BEC7_2046.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2046) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2046_00 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_0LE1RF_1RA---_1LG0LF_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2046_01 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1RE0LF_1RC1LE_1LG1LD_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2046_02 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RC_0LE1LD_1RB0LA_1LA0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2046_03 : ~halts (TM_from_str "1RB1LC_0LC1RF_0LA1LD_0LE---_1LF0LC_1RG1LE_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G B [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2046_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1RE_0LE0RB_1LF0LB_0RA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2046_05 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1LA_1LE0RD_1RF1RC_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1LD1RA_1RE0LD_1LF1LC_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2046_06 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD0RG_1LE1LA_0RF---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2046_07 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_1LA0LE_1LF1LG_0RB---_1LD1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2046_08 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LD_1LC0LE_1RF0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_2046_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_1LF1RE_0LG0RF_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_2046_10 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_1RD1RG_0LC0LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_2046_11 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_1LG1LB_0RF---") c0.
Proof. solve_bec7_vm 1000%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_2046_12 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LD_1LA1LF_0RC0RF_0LG0RE_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2046_13 : ~halts (TM_from_str "1RB1LD_1LC0LF_---0LD_1RE1LA_1LB0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2046_14 : ~halts (TM_from_str "1RB1LD_1LC0LG_0RC1RD_1LF1LE_1RC0LE_---1LA_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2046_15 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LC0LD_1RE1LD_1RA0RF_0RG1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RC0RD_1LE1RD_1LA0LF_0LG1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2046_16 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RE0LD_0RC0LG_0LB1RF_1RE0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2046_17 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RE0LD_1RA0LG_0LB1RF_1RE0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2046_18 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_0RF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2046_19 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_0RC1LE_1LA---_1LB1LF_0RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2046_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RE_0LA1LE_0LD1RF_---1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_2046_21 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LC0LA_1LE1RF_1RG1RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2046_22 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD---_1LA0RE_0LG0RF_0LA1LG_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2046_23 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RE_1LA0LA_1RC0RF_0LG---_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2046_24 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_1LA0LD_1RF0RG_1LD1RE_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA---_1RA0RD_1LF0LG_1RD1LE_1LF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
