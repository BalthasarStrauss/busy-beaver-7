(* BEC7_1525.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1525) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1525_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RC_0LE1LD_1LA1LF_1LC1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1525_01 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RB_1RC0LG_0LA0LF_0LE0LD_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1525_02 : ~halts (TM_from_str "1RB1LE_1LB1LC_1RD0LA_0RD0RB_0LF1LE_0LG0LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1525_03 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF0LD_0LE1LG_1LA0RC_---1RA_0LD0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1525_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LA_1RF1RF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1525_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RE1LA_1RF0LG_1RC0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1525_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LD1LE_0LF0LA_1RB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1525_07 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD0RD_1RE1RD_1LF1LC_---1LG_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD0LD_1LE1LD_1RF1RC_---1RG_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=001 *)
Lemma bec7_1525_08 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0RF_1RE0RD_1RC1RG_1LC0LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat F D E [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1525_09 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RD1LC_0LE0RD_1RC1LB_0LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1525_10 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1RG1RF_0RB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1LG1LF_0LB0LB_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1525_11 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_0RF0LF_1LG0LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1525_12 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LA0LB_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1525_13 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LC_1RE1LA_1RF0LF_1LC0RF_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1000 *)
Lemma bec7_1525_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0RB_1LE0LB_0RA0LA_1RD0LD_1LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1525_15 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LF_0LE0LA_1RC1LE_1RB1LF_1RF---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1525_16 : ~halts (TM_from_str "1RB1LG_1LB1RC_---1LD_1RE1LD_1RF0RE_0LG1LC_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1525_17 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_0LC---_1LB0RF_1RA1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_0RC---_1RB0LF_1LA1LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1525_18 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LC1RD_1LA1LE_1LA1LA_0RB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RC1LD_1RA1RE_1RA1RA_0LB0LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1525_19 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RF1RD_1RF1LE_1LB0LE_---0RA_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LF1LD_1LF1RE_1RB0RE_---0LA_0LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1525_20 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD1RC_1LA0LD_0RF0RB_1RA0RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD1LC_1RA0RD_0LF0LB_1LA0LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1525_21 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD0LE_1LA1LC_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1525_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LF1RE_1RB1LE_0LA---_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1525_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LE_1LA0LC_1LF0RD_0LD1RD_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1525_24 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RC_1LE1RF_1LB0LB_1LG0RD_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
