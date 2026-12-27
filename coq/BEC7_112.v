(* BEC7_112.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 112) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_112_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_1RF0RA_1LG0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_1LF0LA_1RG0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_112_01 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0LG_0RF1RD_1LC1RE_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0RG_0LF1LD_1RC1LE_0LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_112_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LB_1RA0RF_0LG0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RB_1LA0LF_0RG0LG_1LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_112_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RF0RC_1RG0LF_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LF0LC_1LG0RF_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_112_04 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_1RA0RF_1RC0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_1LA0LF_1LC0LG_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_112_05 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LC_1LE1LA_1LC0RA_1RB0RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LD0RC_1RE1RA_1RC0LA_1LB0LG_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_112_06 : ~halts (TM_from_str "1RB---_1LC1RF_1LC1LD_0LE0LG_1LA1LE_0RF1RC_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_112_07 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LB_1LE0LD_0LF0RB_1RG0LE_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_112_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LC_1LE0LD_0LF1LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_112_09 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC0RD_0RB0LF_0LE1LC_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC0LD_0LB0RF_0RE1RC_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_112_10 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RF_1LE1LD_1RF0LC_1LA1RG_0LA0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat D G C [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_112_11 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RC_1LE0LD_0RF0RG_0RA1RF_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LC_1RE0RD_0LF0LG_0LA1LF_1LA1RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_112_12 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LB1LD_1LB0RE_1LA1LG_1RD0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_112_13 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LC_0LE0RD_1RC1LB_0LA0LG_0RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_112_14 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0LC_1RF0RE_1LC1RE_0RG1RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0RD0RC_1LF0LE_1RC1LE_0LG1LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_112_15 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1LF_1LE0RD_0LA0LF_1RG0RF_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_112_16 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_0RF0LE_0LD1RG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_0LF0RE_0RD1LG_0LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_112_17 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0RA_0LB1LE_0LF1RB_0LG1LF_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_112_18 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LD0LE_1RA1RC_---1RG_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RD0RE_1LA1LC_---1LG_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_112_19 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_1LE0LD_0LF1LE_1RA0RG_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_1RE0RD_0RF1RE_1LA0LG_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_112_20 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LG0LF_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_112_21 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LF_0LB1LE_1RC1LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_112_22 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LF_1LG1LF_0LD0RB_1RB1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_112_23 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RC_1LB0RG_1LF0LF_0LA0LD_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_112_24 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_1RA0LF_1LC0LG_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
