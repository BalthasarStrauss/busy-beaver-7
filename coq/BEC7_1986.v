(* BEC7_1986.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1986) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1986_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_0LG1LA_0RG1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1986_01 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD1LA_1RE1LD_0LC0RE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1986_02 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD1LA_1RE1LD_0LC0RE_1LG0LB_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1986_03 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD1LA_1RE1LD_0LC0RE_1LG0LB_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1986_04 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD0LC_0RD1RE_1LF0RE_0LB0LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1986_05 : ~halts (TM_from_str "1RB0LG_1LC---_1LD1RC_0LE0LD_1RE0RF_1LD1RG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RD1LC_0RE0RD_1LE0LF_1RD1LG_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1986_06 : ~halts (TM_from_str "1RB0LG_1LC---_1RD1RC_1LE0RC_1RG0LF_0LE1LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1LD1LC_1RE0LC_1LG0RF_0RE1RF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1986_07 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LD1LE_1RF0LE_0RF1RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1986_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA1LD_1RB1LF_0RB1RA_0LE---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1986_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA1LD_1LE1LC_1RF---_0RB1RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1986_10 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD1LA_1RE0LD_0RE0RF_0LA1LD_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1986_11 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RD0LC_1LE0RB_1LF---_1LB1LD_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LD0RC_1RE0LB_1RF---_1RB1RD_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1986_12 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RE0LD_1LB0LC_0RA1RF_0RA1RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LE0RD_1RB0RC_0LA1LF_0LA1LC_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1986_13 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RG_1RE1RB_1LF1RE_0LA0LF_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LG_1LE1LB_1RF1LE_0RA0RF_0LC1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1986_14 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD1LC_1RA1LE_1LB1RF_---0LA_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1986_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RA1LE_0LF0LE_1LA0LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1986_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LE_0RC0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1986_17 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LB_1LF---_1LG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1986_18 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LF1LD_0LE---_1RA1RF_1LG0LC_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1986_19 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LF0LD_1LE1LG_0LB0LC_1RA1LC_0LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1986_20 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LE1LD_0LC0LB_1RF---_1RA1LF_0LG0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_1986_21 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RD1LB_1LE1LG_1RF0LE_0LG1RA_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1986_22 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LD1LB_0RE0LF_1RA1LF_0LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1986_23 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RD1LB_0LE---_1RA1LF_0LE0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1986_24 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_1LE0LF_1RC0LD_1LG1RC_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
