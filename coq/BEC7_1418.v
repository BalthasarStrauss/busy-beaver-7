(* BEC7_1418.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1418) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1418_00 : ~halts (TM_from_str "1RB1LF_1LB1LC_0RD0RC_1RF0RE_---1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_0LD0LC_1LF0LE_---1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1418_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LC1LD_0RE1LA_0RG1RD_0RD---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RC1RD_0LE1RA_0LG1LD_0LD---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1418_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_1RA0LE_1LG0RF_1LG1RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1418_03 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LB1RF_0RG0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RB1LF_0LG0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1418_04 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LB1RF_1RG0RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RB1LF_1LG0LB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1418_05 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1418_06 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_1LG1LE_0LF0LF_1LA0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1418_07 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD1LE_1LE0RD_0LB1LC_1LE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1418_08 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD0LD_1RE0LC_1LA0RG_1LA0RB_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1418_09 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE0LE_0LF1RG_0RG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1418_10 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD0LB_0LE1LC_0RA1RG_0RE0RB_1RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=01 *)
Lemma bec7_1418_11 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD1LB_1LB0RE_1RD0RE_0LA0LE_0LE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat B E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1418_12 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LG1LD_0LE---_1RF0LE_0RF1LA_1LE1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1418_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RD1LC_1RE0RD_0LF1LB_0LA1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1418_14 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LF0LD_0LE0LC_1RF1RA_0RE0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0RF0RD_0RE0RC_1LF1LA_0LE0LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1418_15 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD1RC_0RB0LD_---0RF_1LC0RA_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD1LC_0LB0RD_---0LF_1RC0LA_0LG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1418_16 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RD1LC_1LE0RD_1RB---_0LA1LD_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1418_17 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD---_0LE0RD_1RF1LB_1RD1LF_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1418_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RE_1RF1LC_1RB1LE_0LA0LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1418_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD---_0RE0RB_0LF0LC_0LA1LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1418_20 : ~halts (TM_from_str "1RB1LG_1RC1LE_0LC1LD_0LG1RB_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1418_21 : ~halts (TM_from_str "1RB1RA_0LC0RB_0RE0LD_0LE1LD_1RA0LF_---0LG_1LE1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1418_22 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0RC_1LE1RC_1LF0LE_0RA1LG_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1LD0LC_1RE1LC_1RF0RE_0LA1RG_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1418_23 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD0LC_0RE1RA_1RB1RF_1RG1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD0RC_0LE1LA_1LB1LF_1LG1LD_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1418_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LF_1RA1RF_0RG0RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RF_1LA1LF_0LG0LE_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.
