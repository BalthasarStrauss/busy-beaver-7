(* BEC7_717.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 717) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_717_00 : ~halts (TM_from_str "1RB---_0LC0RB_0RE1LD_1LE0LG_1RF0LC_1RB1LF_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_717_01 : ~halts (TM_from_str "1RB---_0LC0RD_1RE1RD_1LE0LD_0RG1LF_1LD1RF_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1LE1LD_1RE0RD_0LG1RF_1RD1LF_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_717_02 : ~halts (TM_from_str "1RB---_0LC1LD_1LA0LB_1LC1LE_1RF0RB_1RG1RF_1LE0RF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D F (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=001 *)
Lemma bec7_717_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LB1RD_1RE0RG_1RC1RA_1LG0LF_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RB1LD_1LE0LG_1LC1LA_1RG0RF_1RC0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_717_04 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RD_0LE1RE_1RA1LF_0RD0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_717_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RA_0LE0LF_1RE0LD_1RB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_717_06 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1RE0LF_0LA1LF_0LG1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_717_07 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RF_0LE0LD_1RA1LC_1RE1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LF_0RE0RD_1LA1RC_1LE1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_717_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RG_1RF0LE_0RC0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LG_1LF0RE_0LC0LA_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_717_09 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RB_0LD0LE_1RF0LG_1RF1RB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LB_0RD0RE_1LF0RG_1LF1LB_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_717_10 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RB_1LE1RC_0LF0LE_0RG1LD_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LB_1RE1LC_0RF0RE_0LG1RD_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_717_11 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_0RE1RE_1LF0RD_0LG1RE_0LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_717_12 : ~halts (TM_from_str "1RB---_1LC0LD_1LA1LB_1LC0LE_0LF0RF_1RG0LF_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_717_13 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1LD_1LA0LG_1RF1LE_0RB0RF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_717_14 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RE0LD_0LC1RF_0RG0LB_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LE0RD_0RC1LF_0LG0RB_0RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_717_15 : ~halts (TM_from_str "1RB---_1LC0RA_1RG1LD_1RE0LC_1LF1RE_0RC0LF_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LG1RD_1LE0RC_1RF1LE_0LC0RF_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_717_16 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA1LE_1LG1LF_1RC0LG_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_717_17 : ~halts (TM_from_str "1RB---_1LC0RB_1RD1LD_1LA0LE_1LE1LF_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_717_18 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1RE0LD_0LF1RF_0LB0RG_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1LE0RD_0RF1LF_0RB0LG_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_717_19 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1RE0RD_1LF0RD_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1LE0LD_1RF0LD_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_717_20 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LA0LG_0RE1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_717_21 : ~halts (TM_from_str "1RB---_1LC1LC_0LG0RD_0RC0LE_1LF1LA_1RC0LE_1RF1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_717_22 : ~halts (TM_from_str "1RB---_1LC1LE_1RE0LD_1LC1LB_1LG0RF_0RE1RC_0LA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_717_23 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0RD_0RD0RB_1LA0LG_1RD0LF_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_717_24 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_1LE1LC_0RF0RG_0RB1RG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_1RE1RC_0LF0LG_0LB1LG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
