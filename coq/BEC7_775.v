(* BEC7_775.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 775) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_775_00 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0LC_0LF1RF_0RD0LG_---1LA") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_775_01 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LD0RB_1LE1RD_0RA0LE_1RC---_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LG_1RD0LB_1RE1LD_0LA0RE_1LC---_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_775_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1LE_1LE---_0LF0LD_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_775_03 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0RA_1LE1RD_0LF0LE_0RG1LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD0LA_1RE1LD_0RF0RE_0LG1RA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_775_04 : ~halts (TM_from_str "1RB1LF_1LB1LC_1RD1LC_1RE0RD_0LF1RG_0LA1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_775_05 : ~halts (TM_from_str "1RB1LF_1LC0LG_0LF1LD_1RE1LD_1RC0RE_0LA1LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_775_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LE0LD_0LC0LE_1RE1RA_---0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0RE0RD_0RC0RE_1LE1LA_---0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_775_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE0LD_1RA1LD_0RB0LD_0RF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_775_08 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0RC_1LE1RC_1RA1LD_1LG0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_775_09 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LF1RF_1RG0RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RF1LF_1LG0LB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_775_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RC0LD_1LA1LG_0RB---_1RC0LF_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_775_11 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD1RD_0LA0RE_0RF0RD_1LB1LA_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_775_12 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD1LC_1RE0RD_0LF1LB_0LA1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_775_13 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RF0LD_1RE0LD_0RE0RB_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_775_14 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RF0LD_0LE1LF_1LA---_0LD1RA_1LA0RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_775_15 : ~halts (TM_from_str "1RB1LG_1LC1LB_---1LD_0LE0LA_1RF0LG_0RF1RA_0LE0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_775_16 : ~halts (TM_from_str "1RB1LG_1LC1LC_1RD1LC_1RE0RD_0LF1LB_0LA1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_775_17 : ~halts (TM_from_str "1RB1LG_1LC1RB_---1RD_1RE1LD_1RF0RE_0LG0LB_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_775_18 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LD1LB_1LE0LG_1LA1LE_1RB0RF_---0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_775_19 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0RC_0LE1LD_0LF0LA_1RA1LE_1LC0LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G C (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_775_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RC_1LA1LE_1LF1LB_---0LG_1LA0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_775_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LF_1LB1LE_0LG1LC_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_775_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RF_0LA1LE_1LC0RB_1RB1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_775_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RE_0LC0RA_1LF0LD_---0LG_1LA1LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_775_24 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD0RB_1RE1LC_1LF0LA_0RA0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
