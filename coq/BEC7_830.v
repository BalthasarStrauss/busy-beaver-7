(* BEC7_830.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 830) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_830_00 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0RG_1LE0RD_0LE0LA_0RC1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD0LG_1RE0LD_0RE0RA_0LC1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_830_01 : ~halts (TM_from_str "1RB0LG_0LC0LG_0LD1LB_1LE1RB_1LF---_0RA0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_830_02 : ~halts (TM_from_str "1RB0LG_0LC0RC_0LA1LD_1RE1LD_0LF0RE_0RD1LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_830_03 : ~halts (TM_from_str "1RB0LG_0LC0RD_0LE1LA_0RB0LG_1LF---_1RG0LD_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_830_04 : ~halts (TM_from_str "1RB0LG_0LC1RB_0LA1LD_1RE1LD_0LF0RE_0RD1LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_830_05 : ~halts (TM_from_str "1RB0LG_0RC---_0LC1LD_1RE0RA_0RG1RF_1RE0RD_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RC1RD_1LE0LA_0LG1LF_1LE0LD_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_830_06 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE---_0LA1LD_1RB1LF_0LF1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_830_07 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1LA_0LE1LD_1RA0LF_1LC0RC_0LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_830_08 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD1LB_1RB0RE_1RC0RE_1RF0LA_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_830_09 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD0RC_0LF1RE_0LA1LE_1RA---_0LG1RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat E C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_830_10 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB0LE_1RF0RE_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_830_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA0LF_0RG---_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_830_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE0RD_1LF0RE_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_830_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LF0LA_1RF1LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_830_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA0LF_1RB0LB_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_830_15 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1LF0RB_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_830_16 : ~halts (TM_from_str "1RB0RA_0LB1LC_1RB0LD_1RE0LF_1RA1LE_1LG1LD_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_830_17 : ~halts (TM_from_str "1RB0RA_0LC0LF_0LE1LD_0LC0LB_1RF---_1LG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_830_18 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RF1RD_0LE0LB_1LF1LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_830_19 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RE1LD_0LC---_1LF1LE_1RG0LF_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_830_20 : ~halts (TM_from_str "1RB0RA_0LC0RC_0LF1LD_0LE0LG_1RC1LB_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_830_21 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RD1LB_1LE1LD_1RF0LE_0LD1RA_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_830_22 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RE_0LF1LB_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_830_23 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RG1LD_1LE1LB_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_830_24 : ~halts (TM_from_str "1RB0RA_0LC1LE_1LD1LB_1LA0LF_1RA1LE_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
