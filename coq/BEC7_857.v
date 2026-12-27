(* BEC7_857.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 857) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_857_00 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD0LE_1LC---_1RA0LB_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_857_01 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1LC_0LE0RD_0LA1LF_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_857_02 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RB_0LD1RE_0LA0RG_1RD1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LB_0RD1LE_0RA0LG_1LD1RA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_857_03 : ~halts (TM_from_str "1RB1LF_0RC1RD_1RD0LC_1RE0LF_0LA0RG_1LB1LA_---0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_857_04 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RD1LC_1RE0RD_0LF1RG_0LA1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_857_05 : ~halts (TM_from_str "1RB1LF_1LC---_0RC1RD_1LA1LE_1RC0LE_0LG1LE_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_857_06 : ~halts (TM_from_str "1RB1LF_1LC---_1LE0LD_0LC1LF_1RA1RE_1LC0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1RE0RD_0RC1RF_1LA1LE_1RC0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_857_07 : ~halts (TM_from_str "1RB1LF_1LC1LG_1LE0RD_0RD0RB_1RA0LF_---1LA_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_857_08 : ~halts (TM_from_str "1RB1LF_1LC1RC_0RG0LD_1RE0RD_1LF1RD_1LA0LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LC_0LG0RD_1LE0LD_1RF1LD_1RA0RF_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F A [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_857_09 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD1RC_1LE0LD_1RA1RG_---0RE_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD1LC_1RE0RD_1LA1LG_---0LE_0LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_857_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0RG---_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_857_11 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_0RB1LE_0LG0LF_0RE---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_857_12 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_1RB1LE_0RC0LF_1LG0LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_857_13 : ~halts (TM_from_str "1RB1LG_0LC---_0LD1RD_1RE1RF_1RF0RE_0LA1LG_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_857_14 : ~halts (TM_from_str "1RB1LG_0LC---_1RD0LD_1LE0RD_0LF1LE_1RC1LA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_857_15 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE0RC_0RF1LG_---0LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_857_16 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_0LE0LG_1LB---_1RB1LF_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_857_17 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RA1LB_0RE0RD_1LF1RB_0LG---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_857_18 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RE0LD_0LE1RG_1RF---_1LD0RB_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_857_19 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RE_1RC0LA_1LE0LF_1RC1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_857_20 : ~halts (TM_from_str "1RB1LG_1LC0LA_1LE1LD_0LB0RF_1RF1LF_1LE0RD_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_857_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LF1LE_1RB1LE_0LA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_857_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LG0LE_1RF---_1RB1LF_1LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_857_23 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0LB_0LE1LD_1RA0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_857_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1LF_0LF1RE_1RB0LC_0LA1LE_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
