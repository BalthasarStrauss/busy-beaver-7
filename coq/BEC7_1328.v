(* BEC7_1328.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1328) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1328_00 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA1LE_1LF0RA_1RA0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1328_01 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RB_0RF0LE_0LD1LC_---1LA_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LB_0LF0RE_0RD1RC_---1RA_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1328_02 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LB_1RE0RF_0LF---_0RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RB_1LE0LF_0RF---_0LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1328_03 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RE1RA_1LB1RD_0RF1RE_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LE1LA_1RB1LD_0LF1LE_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1328_04 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LG0RA_0RE---_1LF0RE_0LF0LC_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RG0LA_0LE---_1RF0LE_0RF0RC_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1328_05 : ~halts (TM_from_str "1RB1RD_1LC1RF_---1RD_1LE0RD_0LE1LA_0RG1LF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_---1LD_1RE0LD_0RE1RA_0LG1RF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1328_06 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_0RG0LF_---1LD_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1328_07 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LG0LF_---1LD_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1328_08 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1328_09 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA0RG_0RE0LE_0RG1LF_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_1RA0LG_0LE0RE_0LG1RF_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0101 *)
Lemma bec7_1328_10 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LC0RA_1LE1RG_1LF0LE_0RB0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_1RC0LA_1RE1LG_1RF0RE_0LB0RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A E E (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1328_11 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_1LC1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_1RC1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1328_12 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1LC_1LA0RA_1RF1RA_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0RC_1LD1RC_1RA0LA_1LF1LA_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1328_13 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_1LC0LD_1RA0RF_1RA0RG_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LE1RD_1RC0RD_1LA0LF_1LA0LG_1RC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1328_14 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD1LD_1RE0LD_1LC0RF_0RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_0RD1RD_1LE0RD_1RC0LF_0LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1328_15 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1RA0RF_1LD1RE_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_---0RD_1LA0LF_1RD1LE_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1328_16 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LC1LD_1RA1LD_1RG1RB_0RB1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RC1RD_1LA1RD_1LG1LB_0LB1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1328_17 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LA1LF_---0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1328_18 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD---_1RC1LA_1LF0RE_0LF0RG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD---_1LC1RA_1RF0LE_0RF0LG_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1328_19 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD0RF_0LD0LA_1LD0RE_1LA1RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD0LF_0RD0RA_1RD0LE_1RA1LG_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1328_20 : ~halts (TM_from_str "1RB1RE_1RC1RF_1RD1LE_0LD1LA_1LD0RE_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1LD1RE_0RD1RA_1RD0LE_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1328_21 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RA0LG_0RB1RA_---1LD_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1328_22 : ~halts (TM_from_str "1RB1RF_0LC1LD_1LD1LB_0LE1LG_1RF0LE_0RF0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1328_23 : ~halts (TM_from_str "1RB1RF_0LC1LD_1RC1LB_1RA0LE_0LD---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1328_24 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LB0RG_0LB1RB_1RD---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RB0LG_0RB1LB_1LD---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.
