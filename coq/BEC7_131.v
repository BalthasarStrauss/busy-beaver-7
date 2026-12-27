(* BEC7_131.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 131) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0111 *)
Lemma bec7_131_00 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RC_0RG0LA_1LF0LD_0LC1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_131_01 : ~halts (TM_from_str "1RB1LF_0LB1LC_0LD1LD_1RA0LE_0LD---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_131_02 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LE1LD_1LB0RA_0RF1RB_1LA---_1RC0RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_131_03 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LA0LB_1LC0RE_1RD1RE_1RG1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_1RA0RB_1RC0LE_1LD1LE_1LG1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_131_04 : ~halts (TM_from_str "1RB1LF_0LC1RA_1LD1LB_1RE---_1RB0RE_0LG1LA_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_131_05 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD0LB_1LA1LG_0RB0RE_0LE0LC_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_131_06 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_131_07 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LD_0LF1LC_1LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_131_08 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0LD_1LE1RA_0LA0LG_1LA0RB_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_131_09 : ~halts (TM_from_str "1RB1LF_0RC1LC_1RD1LG_0LE0RD_0LA1LF_1RB---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_131_10 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RG_1LE1RD_0LF0LE_0RC1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LG_1RE1LD_0RF0RE_0LC1RA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_131_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LC1LD_0RE1LA_0RG1RD_0RD---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RC1RD_0LE1RA_0LG1LD_0LD---_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_131_12 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RE0LD_1LB0LC_0LG0RA_0RF0RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LE0RD_1RB0RC_0RG0LA_0LF0LE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_131_13 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1RE---_0RG0RF_1LB1LE_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1LE---_0LG0LF_1RB1RE_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_131_14 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD---_1RE1RD_1LA0RA_0RE0LF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD---_1LE1LD_1RA0LA_0LE0RF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_131_15 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LC0LD_1RE1RA_0RF---_1LA0LG_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_131_16 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RE_1LA0LD_1RB0RB_1RC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LE_1RA0RD_1LB0LB_1LC1RG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_131_17 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0RC_0LE1LG_---1LA_0LA1LF_0LD1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_131_18 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD1LC_1LE0RD_0LB0LA_0RG0LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_131_19 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0RC_0LE0RE_---1LA_0LG1RF_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_131_20 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LD1RC_0LG1LE_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_131_21 : ~halts (TM_from_str "1RB1LG_0LC0LG_---1LD_0LE0RD_1RF1LB_1RD1LF_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_131_22 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LD_0LE1LD_1RF0LA_1RB1RD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_131_23 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LD1LB_1LE0LC_1LA0RC_0RA0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_131_24 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RD1LC_1LB0LE_1RF1LE_0RD0RF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
