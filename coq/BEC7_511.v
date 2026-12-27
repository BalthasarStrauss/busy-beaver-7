(* BEC7_511.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 511) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_511_00 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA1RC_0LF0LD_1LG0LE_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_511_01 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_0LD0LE_1RG1LA_0RC---_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LF_0RD0RE_1LG1RA_0LC---_0LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_511_02 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD0RC_0LA1LD_1LF1RD_0LG---_0LE0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_511_03 : ~halts (TM_from_str "1RB1LF_0LC0LB_1LG0RD_1RE1LD_0LA0RE_0LB1RD_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_511_04 : ~halts (TM_from_str "1RB1LF_0RC0LF_0RD1RD_1LE1RD_0RA0LE_1LG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_0LD1LD_1RE1LD_0LA0RE_1RG---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_511_05 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RG_0RE---_1LF0RE_0LF0LA_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LG_0LE---_1RF0LE_0RF0RA_1LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_511_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD0RC_0RE1LA_1RC1LE_1RE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_511_07 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RC_1RE1LC_0LF0RE_0LA0LG_0LB0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_511_08 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RG_1LE1RD_---0LF_1LA0LD_1RC1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_511_09 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RG_1RE1RD_1LA0RB_1RE0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LG_1LE1LD_1RA0LB_1LE0RF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_511_10 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RE_1LA0LD_1RB0RF_1RC0RG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LE_1RA0RD_1LB0LF_1LC0LG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_511_11 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_0LE1RF_---1LA_0LA1LF_0LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_511_12 : ~halts (TM_from_str "1RB1LG_0LB1RC_1LD0RD_0RE1RD_1LF1RE_0LA0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB1LC_1RD0LD_0LE1LD_1RF1LE_0RA0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_511_13 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD0LD_1LE---_0LF1LE_1RA1LA_1RE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_511_14 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE1LD_1RF0LA_0LB0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_511_15 : ~halts (TM_from_str "1RB1LG_0LC1RD_1RE0RD_0RB---_1LF0LE_0RF1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LD_1LE0LD_0LB---_1RF0RE_0LF1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_511_16 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RA_1LE---_1RA0LF_1RA1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_511_17 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RC_1LE0RD_0LE0LF_1RA0RC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LC_1RE0LD_0RE0RF_1LA0LC_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_511_18 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0RB_1LE0LF_0LF1LE_1LA---_0LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_511_19 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RB_0LE0LA_1LF1LA_---1LC_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_511_20 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RD1LC_0LE0RD_1LF0RF_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_511_21 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LB_0LE0RD_1RC1LE_0LA0LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_511_22 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LF0LD_1LE---_0LF1LE_1RA1LA_1RE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_511_23 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LF1LA_1RE0LD_0RE0RB_1RB1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_511_24 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RD_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LD_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
