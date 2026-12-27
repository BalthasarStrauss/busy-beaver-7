(* BEC7_2091.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2091) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2091_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LF0LG_1RB0LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2091_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LF0LG_1RB1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2091_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF1LF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2091_03 : ~halts (TM_from_str "1RB1LD_1RC1LD_0LA0RC_1LF1LE_0LF---_1RG0LB_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_2091_04 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LE_1RB0LD_1RB0RF_1RG0RD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RE_1LB0RD_1LB0LF_1LG0LD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2091_05 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_---1LC_1LG0RF_0RE0LA_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_---1RC_1RG0LF_0LE0RA_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2091_06 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RE_0RE1RD_1LF1RG_1LA0LA_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LE_0LE1LD_1RF1LG_1RA0RA_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2091_07 : ~halts (TM_from_str "1RB1LE_0RC1RD_1RD0RC_1LA0LG_0LF1LA_---1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2091_08 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1LC0LF_1LG0LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2091_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LE1RD_1RC0RB_1LA1LF_0LG0LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2091_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RD0LD_0LE1LG_1LA0RC_1RA0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2091_11 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1LE_0LG1LA_1RF0LE_0RF0RC_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2091_12 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LE1LF_1LG1RF_0LA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2091_13 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0LG_1LA0RF_---1LD_0RD1RC_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2091_14 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RB_1LE0LE_0RF0LD_1LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LB_1RE0RE_0LF0RD_1RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_2091_15 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RB_0LA---_1RF0LE_0RG1LC_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1LB_0RA---_1LF0RE_0LG1RC_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_2091_16 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RB_0LA1LB_1RC0LE_0RG1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LB_0RA1RB_1LC0RE_0LG1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2091_17 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LG_0LD1LF_---0RA_0LD0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2091_18 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LB1RF_1RE0LE_1LB1LA_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2091_19 : ~halts (TM_from_str "1RB1LF_0LC0LA_1RD1LC_1RE0RD_0LA1RC_0LA0LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2091_20 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RG1LD_1LE0LF_1RC0LA_1LA0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2091_21 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LB0LD_1RE---_1LF0RB_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_2091_22 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA---_0RF0LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2091_23 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA1LA_1LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2091_24 : ~halts (TM_from_str "1RB1LF_1LB1LC_0LD---_1RE0LD_0RE1RF_1LG0RF_0LB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
