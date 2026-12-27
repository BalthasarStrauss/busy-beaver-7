(* BEC7_1710.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1710) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1710_00 : ~halts (TM_from_str "1RB1RB_1LC0RD_1LE1RD_0RF0RB_---0RF_1RA0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1710_01 : ~halts (TM_from_str "1RB1RB_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LG---_1RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1710_02 : ~halts (TM_from_str "1RB1RB_1RC---_1LD1RC_0LE0LD_1RE0RF_1LG1RF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_1RD1LC_0RE0RD_1LE0LF_1RG1LF_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1710_03 : ~halts (TM_from_str "1RB1RB_1RC1LF_0LD0RA_0LE1LD_0LF0LG_1LB0RC_---0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A B [1] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1710_04 : ~halts (TM_from_str "1RB1RB_1RC1LG_0LD0RA_1LE0RE_0LF---_0LG0LD_1LB0RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A B [1] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1710_05 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0RG_0LD0LE_1RF1RB_1RA---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LE_1RD0LG_0RD0RE_1LF1LB_1LA---_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1710_06 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD1RF_1LE1RA_0RF0LE_0LG1LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_0LD1LF_1RE1LA_0LF0RE_0RG1RD_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1710_07 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RB1LF_1RG0RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LB1RF_1LG0LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1710_08 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_0LA1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_0RA1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1710_09 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RG1LD_1RA0RE_1LF1RE_0LC0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0LG1RD_1LA0LE_1RF1LE_0RC0RF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1710_10 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD0RB_1RB0LE_0LG1LC_1LF1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD0LB_1LB0RE_0RG1RC_1RF1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1710_11 : ~halts (TM_from_str "1RB1RD_0RC0RF_0RD---_1LE0RC_0LE1LA_1LG1RF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LF_0LD---_1RE0LC_0RE1RA_1RG1LF_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1710_12 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LD_1RE0LB_---1LF_1LD1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RD_1LE0RB_---1RF_1RD1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1710_13 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0LB_1RE1LC_0RA0RE_1LA1LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1710_14 : ~halts (TM_from_str "1RB1RD_1RC0RF_0RD1LB_1LE0RD_0LE1LA_0LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0LD1RB_1RE0LD_0RE1RA_0RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1710_15 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LA1LF_---0RD_1LD0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1710_16 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB1RE_---0LF_0LC1LG_1LD1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_1710_17 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD1RE_1LB0LD_1RF0RC_1RB---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_1RD1LE_1RB0RD_1LF0LC_1LB---_1RB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1710_18 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1LF_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1RF_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1710_19 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1LC_1RE0RA_1RF1RA_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0RC_1LD1RC_1LE0LA_1LF1LA_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1710_20 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1LC_1RE1RG_1RF1RA_1LB0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0RC_1LD1RC_1LE1LG_1LF1LA_1RB0LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1710_21 : ~halts (TM_from_str "1RB1RE_0LC---_0RD0LB_1LE0RA_1LF1RC_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0LD0RB_1RE0LA_1RF1LC_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1710_22 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1RC_1LA0LE_1LF1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1710_23 : ~halts (TM_from_str "1RB1RE_0LC0LB_---1LD_1RA1LD_1RF0RF_0RG1RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RB_---1RD_1LA1RD_1LF0LF_0LG1LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1710_24 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RA0LB_1LC0RE_1RD1RF_1RD0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RD_1LA0RB_1RC0LE_1LD1LF_1LD0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
