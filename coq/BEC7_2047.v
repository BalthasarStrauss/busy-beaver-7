(* BEC7_2047.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2047) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2047_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RF0LG_1RG1RG_0LB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2047_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0RE_0LA1RE_1LA0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2047_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LA1LF_---0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2047_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1LB0LF_0LG1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2047_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_---1LE_0RC1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2047_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1RC0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2047_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LF0LG_0RF1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2047_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA1LE_1LG1LE_1RF0LE_0RF0RD_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2047_08 : ~halts (TM_from_str "1RB1LD_1RC1LE_1RD0RC_1LA1RC_1LB0LF_1LG0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2047_09 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LB1LE_0LF---_1LD0LA_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2047_10 : ~halts (TM_from_str "1RB1LD_1RC1LG_1RD0LG_0LE0RA_0LG0LF_---1LA_1LC0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2047_11 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LF0LE_1LG---_1RG1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_2047_12 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_1LB0LF_1LG0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2047_13 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD1LG_0LB0RD_1RG0LF_0LB---_1LC0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2047_14 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RE1LD_0LB0RG_1RF1LE_0LG0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2047_15 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LE0LD_0LC1LB_0RF---_1RF1RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1RE0RD_0RC1RB_0LF---_1LF1LG_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2047_16 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LF1LD_1RE0LD_1LA1RD_0RA1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2047_17 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF0LD_0LE0LF_1LA0RG_1RB1RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2047_18 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF0LD_0LE0LG_1LA0RC_---1RA_1RB1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2047_19 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD1RC_1LA0LD_0LF0RF_0RA1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_1RD1LC_1RA0RD_0RF0LF_0LA1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2047_20 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LG0RB_0LA0RD_0LF---_1LC0LB_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2047_21 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RF_1LA1LE_---0LF_0RC1RB_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_2047_22 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LG_0LA0LE_1LC1RF_1LA---_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_2047_23 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RB_0LE0RB_---1LF_1LG0LF_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LB_0RE0LB_---1RF_1RG0RF_0LC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2047_24 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LG_0LD0LF_---0RG_0LD0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
