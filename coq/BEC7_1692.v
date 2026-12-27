(* BEC7_1692.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1692) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1692_00 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LD1LC_1RE1LC_1LA0LG_1LE0RB_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1692_01 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LE0LD_0RB1LG_1LA0RC_1RA0RB_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F A [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1692_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD0LA_0LA1LD_1LB0RG_0LB---_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD0RA_0RA1RD_1RB0LG_0RB---_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1692_03 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LA_0LA0RD_1LF0LE_1LD0LG_---1LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1692_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RE_0LA1LB_1RC0LE_0RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LE_0RA1RB_1LC0RE_0LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1692_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA0LE_1RA1RF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1692_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RD0LA_1LF0LE_1LB0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1692_07 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1692_08 : ~halts (TM_from_str "1RB1LF_0LC0RB_1LE0LD_1LA0RF_1RD1LC_1LA1RG_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1692_09 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LE0LD_0LE---_1LA0LB_1LC0RG_1RF0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1692_10 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1LG_0RE0LG_1LF0RE_0LF0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_1LD1RG_0LE0RG_1RF0LE_0RF0RA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1692_11 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD---_0RE1RE_1LA0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD---_0LE1LE_1RA0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1692_12 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RC_1LE1RD_0LA0LE_---1LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LC_1RE1LD_0RA0RE_---1RA_0LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1692_13 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LC0LE_1LC0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1692_14 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD0RB_1LE0LF_---1RB_1LF1RA_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C D [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1692_15 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1LG_1LE---_1RA0LF_0RB1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1692_16 : ~halts (TM_from_str "1RB1LG_0RC1LF_0LD0RB_0LE---_1RA1LC_0LG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1692_17 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD0RC_1RE0RD_1RF1RD_0LA---_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_1RD0LC_1LE0LD_1LF1LD_0RA---_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G A [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1692_18 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LB1LD_1RE1LD_1RC0RE_1RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1692_19 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LC1RE_1LG1RF_1RD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RC1LE_1RG1LF_1LD0LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1692_20 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1692_21 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LD_1LE0RD_0LF1LE_1RC1LA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1692_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD1RB_1RE1RD_0LF0LG_---1LE_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1692_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RB_1LA1LE_0LF0LF_1LD0LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1692_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RF_0LF1LE_---1LB_1RG0RC_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
