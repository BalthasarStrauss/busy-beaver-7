(* BEC7_1761.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1761) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1761_00 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_1RE0LC_0RA0RF_0LF0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_1LE0RC_0LA0LF_0RF0LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1761_01 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0RE0RB_0LF1RE_---0RB_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RC_0LE0LB_0RF1LE_---0LB_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1761_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0RF0RA_0LD0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0LF0LA_0RD0RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1761_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF0LD_1LE1LB_1RF0LC_1RA0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LF0RD_1RE1RB_1LF0RC_1LA0LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1761_04 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD1RC_1LE1RE_1LB1RF_1RC0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD1LC_1RE1LE_1RB1LF_1LC0LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1761_05 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RF_1LE1RD_0RC0LE_1RD0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LF_1RE1LD_0LC0RE_1LD0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1761_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RF_1LB0LE_1LD0LD_0RC0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1761_07 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1RC_0RE0LD_0LC1RF_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD1LC_0LE0RD_0RC1LF_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1761_08 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD1RB_0LE0LA_0RG1LF_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD1LB_0RE0RA_0LG1RF_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1761_09 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RF_1RA1LE_1RC0LE_0RD0LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LF_1LA1RE_1LC0RE_0LD0RF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1761_10 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RF_1LE1RD_0RC0LE_0LF0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LF_1RE1LD_0LC0RE_0RF0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1761_11 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RC_0RE0LD_0LC1RF_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LC_0LE0RD_0RC1LF_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1761_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0RE_0RF1RE_---1RD_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0LE_0LF1LE_---1LD_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1761_13 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA0RD_1RE1RF_0LD---_0RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA0LD_1LE1LF_0RD---_0LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1761_14 : ~halts (TM_from_str "1RB1LA_0LB1RC_1LD0RD_1RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1RD0LD_1LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1761_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RA1RE_1LF0LG_1LD0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1761_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_1LA0LF_1LE1RB_---1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1761_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1LG0LF_1LE0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1761_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE0LD_0LE1LF_1LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1761_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE0LD_1LE1LF_1RA0LG_0LE0RB_---0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1761_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA0LD_1LB1RE_1LE0LF_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1761_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LF0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1761_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_0LF---_1RC1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1761_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LE_1LG0LF_1LB1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1761_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LB0LE_0RB0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
