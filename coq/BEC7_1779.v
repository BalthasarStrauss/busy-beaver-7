(* BEC7_1779.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1779) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1779_00 : ~halts (TM_from_str "1RB0LG_0LB1LC_1LA0RD_1RC1RE_1RC1RF_0RC---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1RC_1RA0LD_1LC1LE_1LC1LF_0LC---_0RA1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1779_01 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_1RE0RD_0LE1LF_0LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1779_02 : ~halts (TM_from_str "1RB0LG_0LC---_1LF1LD_1RE0LD_0RE0RC_1LA1LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1779_03 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RG1LD_1LE1LA_0RF---_1LB0RF_1RF0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1779_04 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RE0RD_0LF0RD_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1779_05 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RD1LC_0LE0RD_0RC1LF_0LA1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1779_06 : ~halts (TM_from_str "1RB0LG_0LC1RF_---0LD_1LE0LB_1LA1LE_1LA0RF_0LE1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1779_07 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1LC_0RD1LE_1RB0LA_1RB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1779_08 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RF_1RE0LG_1LC---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0LF_1LE0RG_1RC---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1779_09 : ~halts (TM_from_str "1RB0LG_0RC1LC_1RD1LC_0LE0RD_1RC1LF_1LF0LA_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1779_10 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1LC_0LB0RD_0LF1RA_1LC1LA_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1779_11 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RB_0LE1LA_1RC0LF_1LE1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1779_12 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LC_1RE0RD_1LF0RE_0LB0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1779_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LD1LE_1RF0LE_0RF1RB_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1779_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1RB_0RB1RA_0LF---_1LG0LA_1LA0RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1779_15 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LC_0RE1RA_0RB1RF_---1RB_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1779_16 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_1LB1LB_1RD---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1779_17 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LG1LD_1LE1LB_1LA---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1779_18 : ~halts (TM_from_str "1RB0LG_1LC1RB_---1LD_1LA0RE_1RD1RF_---1RD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_---1RD_1RA0LE_1LD1LF_---1LD_0RA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1779_19 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RD0LC_1RE1RA_1LF0RD_1RD0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_0LD0RC_1LE1LA_1RF0LD_1LD0RA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1779_20 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD1RC_0RB0LD_1LD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD1LC_0LB0RD_1RD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1779_21 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD---_1RF0RE_0LB1RD_1LG0RF_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RE_1RD---_1LF0LE_0RB1LD_1RG0LF_0LA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1779_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0RB_1LB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1779_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_0LF0RD_1LA0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1779_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RF1LE_1LB0LF_1RC0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.
