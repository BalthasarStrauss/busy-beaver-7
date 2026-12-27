(* BEC7_392.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 392) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_392_00 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RA_1LA0RC_0LA0LF_1RF1RG_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LA_1RA0LC_0RA0RF_1LF1LG_1LD0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_392_01 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1RC0LF_1LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_392_02 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB0RE_0LF1LG_1RG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_392_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RC_0LA0LG_1LG0RF_1LB0LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_392_04 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RE_---0LA_1RF0RC_1LG1RC_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_392_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RB_1RC0LE_0LA1LC_1RC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LB_1LC0RE_0RA1RC_1LC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_392_06 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RE1LD_1RE1LA_1RG0LF_---0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_392_07 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_1LB---_1RG0LG_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_392_08 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1LC_1RE1LG_0LC0RE_0LB0LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_392_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD---_1RE0RF_1LF1RD_1LG0LA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD---_1LE0LF_1RF1LD_1RG0RA_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_392_10 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LC0LD_1RE0LA_0RB1RA_1LA1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_392_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LC1LD_0RD1RE_1RF1LE_---1RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RC1RD_0LD1LE_1LF1RE_---1LA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=11 *)
Lemma bec7_392_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LC_1RB0RA_0RE1RB_1LG0LD_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [0;1] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_392_13 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RC_1LE1RD_1RD1LA_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_392_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0RE_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_392_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1RA_1LG1LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_392_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1RD_1RD1LA_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_392_17 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1LC_1RE1RA_1LA0RB_0LG1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1RC_1LE1LA_1RA0LB_0RG1RE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_392_18 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0LC_1RE1LC_1RF0RE_1LA1RE_0LG1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_392_19 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LC_0RE0RD_1LF0LC_1LA1RF_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_392_20 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD---_0LE0LF_0LA1LD_1RB1LF_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_392_21 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LC0LD_1RA0LF_1RB0LA_---1LD_1RA1LA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_392_22 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD1RA_1RE---_1RF1RE_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_0RD1LA_1LE---_1LF1LE_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_392_23 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA---_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_392_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LC_1LE0LG_1LA---_0RB1RA_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.
