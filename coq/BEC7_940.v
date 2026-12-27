(* BEC7_940.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 940) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_940_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD0RB_1LD0LE_0LA1LE_0RG1LC_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_940_01 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD---_0LD1RE_1LA0RF_0RG1RE_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_0RD---_0RD1LE_1RA0LF_0LG1LE_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_940_02 : ~halts (TM_from_str "1RB1LE_1LC0LB_0LD1LB_0LE---_1RF0LE_0RF0RG_0LA0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_940_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_0LC1LB_0RF1RE_---0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA0RD_0RC1RB_0LF1LE_---0LG_0RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_940_04 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LC_1RA1LA_1RC0LF_0LG0LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_940_05 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD1RC_0RB0LD_0RG0RF_1LC0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LE_1RD1LC_0LB0RD_0LG0LF_1RC0LA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_940_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_0RE1LC_1LF0RF_1LA0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_940_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RC_1LA1LB_1RC0LE_---0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LC_1RA1RB_1LC0RE_---0LG_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_940_08 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1LE_1LF1LD_0LG0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_940_09 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0LA_1LB0RC_---1LF_0LB0LG_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_940_10 : ~halts (TM_from_str "1RB1LF_0LC0RB_1LD0LD_1RE1LG_1LA0RA_1LA0LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_940_11 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0RC_1LA1RE_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_940_12 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE1LD_0RB0LA_1LG---_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_940_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RE1RD_0RC---_1LF1RE_0LG0LF_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1LE1LD_0LC---_1RF1LE_0RG0RF_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_940_14 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LD1RD_0RE---_1LE0LF_1LA1LB_0RE0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_940_15 : ~halts (TM_from_str "1RB1LF_0LC1LF_1LD1LB_0LE0LB_1LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_940_16 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LF1LC_1LA0RC_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_940_17 : ~halts (TM_from_str "1RB1LF_1LB0LC_0RD1RE_1LA0RC_1RD0LG_---1LD_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_940_18 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_1LB0RA_1RA1LA_1LC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_940_19 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RC_0LE1RF_1LF1LA_0LA1RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_940_20 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RB_0RA0LE_0LD1LC_0LB---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0LB_0LA0RE_0RD1RC_0RB---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_940_21 : ~halts (TM_from_str "1RB1LG_0LC0LF_1LE1RD_0RB0RD_0LG1RF_1RD1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_940_22 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LD_0LE1LD_1RF0LA_1RB1RC_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_940_23 : ~halts (TM_from_str "1RB1LG_0LC0RB_1LF1RD_1LE0RD_1RB1LE_0RD0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_940_24 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RC1RD_1LE1LF_0LC1LE_1RG0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
