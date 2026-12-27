(* BEC7_091.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 91) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_091_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LA0LD_0LE1LD_1RF1LD_0RG0RA_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_091_01 : ~halts (TM_from_str "1RB---_0LC0RE_0RA1LD_1LE1LF_0LF0RB_1RA0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_091_02 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_0LE1RE_1LF1RE_0RG0LF_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_0RE1LE_1RF1LE_0LG0RF_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_091_03 : ~halts (TM_from_str "1RB---_0LC1LF_1LD0LB_0RE1RD_0RA1LA_1LC0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1RD0RB_0LE1LD_0LA1RA_1RC0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B F [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_091_04 : ~halts (TM_from_str "1RB---_0LC1RC_0LG0LD_0LE1LD_1RF1LE_1RG0RC_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_091_05 : ~halts (TM_from_str "1RB---_0LC1RD_1LE0RD_0RB0RD_0LF0LE_1LG0LA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_091_06 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RF_1LE0LC_0LF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_091_07 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RA_0RE1RD_0RF1RD_1LA1LB_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LA_0LE1LD_0LF1LD_1RA1RB_0RB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_091_08 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RE_1LE1RD_0LF0LE_0RA0LD_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LE_1RE1LD_0RF0RE_0LA0RD_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_091_09 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LE_0RE1RD_0RF1RD_1LA1RA_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RE_0LE1LD_0LF1LD_1RA1LA_0RB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=10 *)
Lemma bec7_091_10 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RF_1RE0RG_0LF0RC_0RA1LB_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LF_1LE0LG_0RF0LC_0LA1RB_0RB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B G [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_091_11 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1LB0LE_0LF1LE_1LG1LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_091_12 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1LF_0LE0RD_0LG1LA_1LC0LF_1RB1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_091_13 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD0LE_1RF0RG_1RG1LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD0RE_1LF0LG_1LG1RD_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_091_14 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RB_0LD0LE_1RA1RC_0RA0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LB_0RD0RE_1LA1LC_0LA0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=01 *)
Lemma bec7_091_15 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RB_0LD0LE_1RE1RC_0LF0LG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LB_0RD0RE_1LE1LC_0RF0RG_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_091_16 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_1LE1RC_0RF0LE_0LG1RF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LB_1RE1LC_0LF0RE_0RG1LF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_091_17 : ~halts (TM_from_str "1RB---_1LC0LC_1LF1RD_0RE1RD_1LC0RG_1RD0LF_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RF1LD_0LE1LD_1RC0LG_1LD0RF_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_091_18 : ~halts (TM_from_str "1RB---_1LC0RA_0RE1RD_1LE1RD_0RF0LE_0LD1RG_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LE1LD_1RE1LD_0LF0RE_0RD1LG_1RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_091_19 : ~halts (TM_from_str "1RB---_1LC0RA_0RE1RD_1LE1RD_1LF0LE_0RF1RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LE1LD_1RE1LD_1RF0RE_0LF1LG_0LB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_091_20 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC0RG_1LB1RF_1RC1RC_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC0LG_1RB1LF_1LC1LC_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_091_21 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1RA0RE_0RF1RC_1LF1LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_091_22 : ~halts (TM_from_str "1RB---_1LC1LC_1LF0RD_0RC1RE_1RC0LG_1LA1LB_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=10 *)
Lemma bec7_091_23 : ~halts (TM_from_str "1RB---_1LC1LD_1LD0LB_0LE0RF_1LA0LD_1LC1RG_0RG1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E G F [0;1] [1;0] [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_091_24 : ~halts (TM_from_str "1RB---_1LC1LG_0RF1LD_0LE1LA_0RB1LE_0RF1RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
