(* BEC7_615.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 615) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_615_00 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0LE_1LB1LA_1RF0RE_0RG0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0RE_1RB1RA_1LF0LE_0LG0LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_615_01 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RF_1LE0RE_1RB0LE_---1RA_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LG_1RD1LF_1RE0LE_1LB0RE_---1LA_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_615_02 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD1RF_1RE---_0LA1RC_1LB0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1RA_1LD1LF_1LE---_0RA1LC_1RB0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_615_03 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LC0LD_1RE0LG_1RF1LE_1LB0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_615_04 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LD1LF_1RE1LD_0RB0RE_0LG1LC_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_615_05 : ~halts (TM_from_str "1RB0LC_1LC---_0RD1RC_1LE0RG_1LF1LE_1RD0LF_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0LD1LC_1RE0LG_1RF1RE_1LD0RF_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_615_06 : ~halts (TM_from_str "1RB0LC_1RC---_0LA1LD_1RE0RF_1RG1RA_0LG1RF_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0RA1RD_1LE0LF_1LG1LA_0RG1LF_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_615_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_615_08 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LA0LD_1LC---_1RF1LE_0LG0RF_0RE0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_615_09 : ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_1LE0LA_1RB0RG_0RF0RG_1RB1RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_615_10 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RC1LB_1LE---_1LF0LD_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_615_11 : ~halts (TM_from_str "1RB0LD_1LC1RD_---1LA_1LE1LD_1RF0LE_0RF0RG_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_615_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_1LE0RD_0LF---_1RB0LG_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_615_13 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1LG_1LE0RD_0LB1LE_0RA0LC_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_615_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA0RE_0LF1RG_1LC0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA0LE_0RF1LG_1RC0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_615_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LG0RF_0LG---_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RG0LF_0RG---_1LA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_615_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_0LG1RF_1RB---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_0RG1LF_1LB---_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=11 *)
Lemma bec7_615_17 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RF_1LC0LE_1LA1LE_1RG0RC_1RC---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F G [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_615_18 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD0RE_0LA1LD_0RF0RB_1LG---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_0RD0LE_0RA1RD_0LF0LB_1RG---_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_615_19 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1LE1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_615_20 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LC_0LA0RD_1LF1LG_1LB0LG_0RD0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_615_21 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0LE_0LC1LF_1LA---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_615_22 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1LG_0LA0RD_1RF---_0LC0LF_1LC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_615_23 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RC_0LA0LD_1RF1LA_1RG---_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1LC_0RA0RD_1LF1RA_1LG---_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_615_24 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1LA1RF_1RB0LA_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1RA1LF_1LB0RA_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A E [1] [0] [1;1] [1;1] 5000%N. Qed.
