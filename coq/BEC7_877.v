(* BEC7_877.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 877) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_877_00 : ~halts (TM_from_str "1RB1LC_0LC0LB_1RE1LD_1LC1LB_1RF0RA_0RG0RE_0RF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat B F A [1;1] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_877_01 : ~halts (TM_from_str "1RB1LC_0LC1LB_0LF0LD_1LE---_1RF1LE_1RG0RF_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_877_02 : ~halts (TM_from_str "1RB1LC_1LA0LB_1RD0LB_1RG0RE_1RG1RF_0RG---_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RB_1LD0RB_1LG0LE_1LG1LF_0LG---_1RC1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_877_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1LF_0LE0RB_1LC0LG_0LE---_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_877_04 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD---_1LA0LG_1RF1LE_1RD0RF_0LD0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_877_05 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LC_1RA0LE_1LG0LF_1RA0RA_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_877_06 : ~halts (TM_from_str "1RB1LC_1LC1RB_0RD0LC_0LB1RE_1LA0RF_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_0LD0RC_0RB1LE_1RA0LF_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_877_07 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_877_08 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RB1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LB1LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_877_09 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RF_0LA1LE_0LG1RC_1RB1LF_0LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_877_10 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0LC_1LE0LA_1RF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_877_11 : ~halts (TM_from_str "1RB1LD_0LC---_1LA1RC_1RE0LE_1LF1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_877_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LF0RE_1LG---_0RG0LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_877_13 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LC1RA_0LE0LD_1RF0RB_1RG---_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RC1LA_0RE0RD_1LF0LB_1LG---_0LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_877_14 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RA0RD_1LA0LE_1LF---_1LD1LC_0LC0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_877_15 : ~halts (TM_from_str "1RB1LD_1LC1RG_---0RD_0LD0LE_0LF1LB_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_877_16 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB1LE_0RG1RB_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_877_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RD_1LE0RA_1RF---_1RB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_877_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RG_1LA0LE_1LA1LF_0LD---_1LD0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_877_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RB_1LA0LE_1LD0LF_1LG1RE_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_877_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF1LG_0RE1LG_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_877_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RD_1LF1LA_0LG---_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_877_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1LF1RD_1RB1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_877_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_0RC0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_877_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RD0LE_1LF1LG_1LA1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
