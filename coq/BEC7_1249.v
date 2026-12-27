(* BEC7_1249.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1249) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1249_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RA0LA_0RF1LF_1RG0LA_1LD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1249_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RA0LA_1RF1LF_1RG1LB_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1249_02 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RG_---1RA_1LF1RF_1RE0LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LG_---1LA_1RF1LF_1LE0RG_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1249_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RB_1LA1RC_1LA0LE_0RG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LB_1RA1LC_1RA0RE_0LG---_1RB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1249_04 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_0RB1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1249_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LA0RC_0LA1LD_1RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RA0LC_0RA1RD_1LG0RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1249_06 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RA_1RE1RD_1LA0RD_0LG1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LA_1LE1LD_1RA0LD_0RG1RE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1249_07 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LE1RD_0RB0RA_0RE1LF_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1249_08 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_0LE1LB_1LB---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1249_09 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE1LB_0LC---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1249_10 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RE1RD_1RE1RA_1LA0RC_0LG1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LD_1LE1LD_1LE1LA_1RA0LC_0RG1RE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1249_11 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RF_1LE0RA_1RB0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LF_1RE0LA_1LB0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1249_12 : ~halts (TM_from_str "1RB0LF_1LC1LD_1RE1LA_0LC0RD_1RD1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1249_13 : ~halts (TM_from_str "1RB0LF_1LC1LF_0RC0RD_1LE1RD_---1LA_1LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1249_14 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RE0LD_1RA0LC_0RF---_1LA1RG_0RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LE0RD_1LA0RC_0LF---_1RA1LG_0LE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1249_15 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LC_1LE0RE_1RF1RB_---0RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RC_1RE0LE_1LF1LB_---0LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1249_16 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LC_1LE0RE_1RF1RB_---1RG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RC_1RE0LE_1LF1LB_---1LG_1RD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1249_17 : ~halts (TM_from_str "1RB0LF_1RC---_0LC1RD_0RE0RA_1LF1RG_0LA1LE_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0RC1LD_0LE0LA_1RF1LG_0RA1RE_0LE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1249_18 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD1LC_0LE0RD_0RC1LA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1249_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1LE1RE_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1249_20 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0LC0LA_---1LG_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1249_21 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD1LC_1RE0RD_0LB1LA_1RC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1249_22 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB1LF_0RB0RB_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1249_23 : ~halts (TM_from_str "1RB0LG_0LC1LA_1LC0LD_1RE1LD_1RF0RE_1LB0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1249_24 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RD1LC_1LB1LE_1RF0LE_0RF0RD_1RC---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
