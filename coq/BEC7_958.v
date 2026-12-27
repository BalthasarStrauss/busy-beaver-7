(* BEC7_958.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 958) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_958_00 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LD0LC_1RD0RE_0RB1RB_---0LG_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RD0RC_1LD0LE_0LB1LB_---0RG_1LE1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_958_01 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LD0LC_0RE1LB_1RA0RF_1LE1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RD0RC_0LE1RB_1LA0LF_1RE1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_958_02 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RD0RD_0LE0RC_1LA1LE_1LC0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_958_03 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1LC_1RE0RD_1LA0LC_0LG0RE_1RE0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_958_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LG_---1LE_0LF1RF_0LA1LC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_958_05 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RB_1RC0LE_0LF0LC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_958_06 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD0RC_1LE1RF_0LG0LD_0LA1LB_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_958_07 : ~halts (TM_from_str "1RB1LG_0LC1RA_0RC1LD_0RB0LE_1LB0LF_---1LE_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_958_08 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LC_1RE1LA_1RF0LF_1LC0RF_0RG0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_958_09 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LD_0LG1LF_0LD---_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_958_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC1LD_0RE0LF_1LE0LA_1RE1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_958_11 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RF_1RE0LA_1RC1LE_1LF0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_958_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RD_1LE1RD_1RC0LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_958_13 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RD0LC_0RD1LE_0RF1LF_0LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_958_14 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LC1LD_1RD0RE_1LF1RE_0RG1LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RC1RD_1LD0LE_1RF1LE_0LG1RA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_958_15 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LE1RD_1RC0RB_1LF1RE_---0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_958_16 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RE1LD_1RC0RE_0LA1LB_1LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_958_17 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD1LC_1RE0RD_0LE1LF_0LG0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_958_18 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG1LG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG1RG_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_958_19 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LE0LD_0LC1LA_0RB0LE_0RF1RB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_958_20 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1LF_1RE1LD_0LC0RE_---0LG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_958_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LE1RB_1LA0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_958_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LC0RD_0RC0LE_1LF---_0LE0LA_1LA1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_958_23 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD---_1RE1RD_1LF0RE_0LF0LA_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD---_1LE1LD_1RF0LE_0RF0RA_0LG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_958_24 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD1RC_1LA1RD_1LF1RE_1LB0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_0LD1LC_1RA1LD_1RF1LE_1RB0RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
