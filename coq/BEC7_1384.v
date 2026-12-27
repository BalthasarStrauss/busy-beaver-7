(* BEC7_1384.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1384) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1384_00 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RE0LD_1RE1LE_1RA0LF_1LA0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1384_01 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RG_1RE1RB_1LF1RE_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD1LG_1LE1LB_1RF1LE_0RA0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1384_02 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RD1LC_1RE0RD_0LF0RG_0LA1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1384_03 : ~halts (TM_from_str "1RB1LF_1LC---_0LC0LD_1RE1LD_1RA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1384_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LC1RD_0LF1RE_0RF0RG_1LA0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RC1LD_0RF1LE_0LF0LG_1RA0RA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1384_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_1LA1LB_0LF1RA_1LA0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1384_06 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LB1RC_1LA0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RB1LC_1RA0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1384_07 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0LE_1LF1LC_0LD0RA_1LA1RG_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1384_08 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD1LE_1LE0RD_0LB1LC_1RE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1384_09 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD0RC_1LE1LF_0LG0LD_0LA1LB_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1384_10 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_0LE1LA_---1LA_0LA1LF_0LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_1384_11 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LD_0LE1LD_1RF0LA_1RB1LD_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1384_12 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE0LG_0RF---_1RB1LF_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1384_13 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LE1LA_1LC0RF_1RF1LB_1RB0RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1384_14 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LD1LC_1RA0LF_0LD0RE_---1LG_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1384_15 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LF1LD_1LE---_0LB1RA_1RB0RB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1384_16 : ~halts (TM_from_str "1RB1LG_0LC1LF_1RD1LB_0RE0RF_1LA0RD_1LE1LC_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1384_17 : ~halts (TM_from_str "1RB1LG_0RC0LB_0RD0RB_1LE0LG_1LF1RA_1LD---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1384_18 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LF_1RC0LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1384_19 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD0LC_0RD1RE_1LE1LF_0LA0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1384_20 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RB_1LD1RE_1LF0RE_0LF1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LB_1RD1LE_1RF0LE_0RF1LG_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1384_21 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD---_1RF0RE_0LB1RD_1LG0RA_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD---_1LF0LE_0RB1LD_1RG0LA_0LF1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1384_22 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RB---_1RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LB---_1LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1384_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_0LF1LC_1RB1LE_1RB1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1384_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RA_1LG1LE_0LF0LF_1LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.
