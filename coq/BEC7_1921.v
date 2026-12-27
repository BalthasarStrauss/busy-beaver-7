(* BEC7_1921.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1921) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1921_00 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1LA_0LC---_0LA0RE_0RB0LG_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=001 *)
Lemma bec7_1921_01 : ~halts (TM_from_str "1RB0LF_0RC1RC_0RD1RG_1LE0RB_0LE1LA_1LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LC_0LD1LG_1RE0LB_0RE1RA_1RG---_1RC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [0] [0] [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1921_02 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LC_0LB0RD_1LF1LA_1LC0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1921_03 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD---_1RE1RD_1LA0RD_0LA1LE_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD---_1LE1LD_1RA0LD_0RA1RE_0RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1921_04 : ~halts (TM_from_str "1RB0LF_1LC---_1RE1RD_0RE0RC_0RF1RE_1LG0LA_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LE1LD_0LE0LC_0LF1LE_1RG0RA_1RA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1921_05 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RE1LA_0LC0RD_1RD1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1921_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LB_1LE0LA_1LF---_1LA1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1921_07 : ~halts (TM_from_str "1RB0LF_1LC1LF_0RD0RC_1LE0LG_1LA---_1RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1921_08 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LD0LC_1RE1RB_0RF---_1RG1RE_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0RD0RC_1LE1LB_0LF---_1LG1LE_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1921_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1LA---_0RB---_1LG1RF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1921_10 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LA_1RE1LD_0LC0RE_1LG0LG_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1921_11 : ~halts (TM_from_str "1RB0LF_1RC0LA_0LD0RC_1RE1LB_1RC1LE_---1LG_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1921_12 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD0RB_1LE1RC_1LA0LE_0RG1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD0LB_1RE1LC_1RA0RE_0LG1RB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1921_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1RB_1LB1RE_1LF1RG_0RG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD1LB_1RB1LE_1RF1LG_0LG0RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B A F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1921_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0RD_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1921_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_0RB1LA_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1921_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1RC0LA_---1LG_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1921_17 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LE_---1LG_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1921_18 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RC_1RE0LA_0LA1LG_1LD---_1LB0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1921_19 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RE_1LE0LG_0LA0RE_---1LD_1LB0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1921_20 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0RG_1LE1RD_0LA0LE_1LA0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD0LG_1RE1LD_0RA0RE_1RA0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1921_21 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1LD_1RE1RA_1LA0RB_0LG1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1RD_1LE1LA_1RA0LB_0RG1RE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1921_22 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RF_1LE0RD_0LE0LA_0LA1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0LF_1RE0LD_0RE0RA_0RA1RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1921_23 : ~halts (TM_from_str "1RB0LG_0LC0LF_1RD1LC_0LE0RD_0RC1LF_0LA1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_1921_24 : ~halts (TM_from_str "1RB0LG_0LC0RD_0LG0LD_0RE1LF_1RA0RD_1LB---_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat G D A [0;0] [1;0] [0;1] [0;1] 5000%N. Qed.
