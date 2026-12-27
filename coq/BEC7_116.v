(* BEC7_116.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 116) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_116_00 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE0RD_1LF1LA_0LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_116_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RB_0LF0LE_0LA1LC_0RA---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LB_0RF0RE_0RA1RC_0LA---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_116_02 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RA_1LE0RD_0LE0LF_1RA1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LA_1RE0LD_0RE0RF_1LA1RA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_116_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RE_0LF1LA_0RC0RE_0LB0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LE_0RF1RA_0LC0LE_0RB0RD_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F D [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_116_04 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA1LD_1LE1LB_1RF---_1LA0LF_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_116_05 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD1RC_1LE0RC_1RG0LF_0LA1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LD1LC_1RE0LC_1LG0RF_0RA1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_116_06 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1LC_0LE0RD_1RC1LA_1RC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_116_07 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE0RB_---1LA_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_116_08 : ~halts (TM_from_str "1RB0LF_1LC---_0RC1RD_1LD1LE_1LA1RE_0LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_116_09 : ~halts (TM_from_str "1RB0LF_1LC---_1LD1RC_1LE0LD_1RF0RA_0RC0RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1RD1LC_1RE0RD_1LF0LA_0LC0LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_116_10 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LC0LD_1RE1RB_1RD1RG_0RB1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RC0RD_1LE1LB_1LD1LG_0LB1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_116_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LC_1LE1RA_1RA---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_116_12 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LD0LC_0RE0RA_0RF1RE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1RD0RC_0LE0LA_0LF1LE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_116_13 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE1RD_---1RE_1LA0RC_0LA1RG_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE1LD_---1LE_1RA0LC_0RA1LG_1RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_116_14 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE1RD_1RE1RD_1LA0RC_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE1LD_1LE1LD_1RA0LC_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_116_15 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0LE0RD_1RC1LA_1LB0LG_0RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_116_16 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LD_1RE0RC_0LA1LB_1LB1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_116_17 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD1RB_1LE1LD_1RC1LA_1RC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D B C [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_116_18 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0RC_1RB1LE_0LA1LE_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_116_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA---_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_116_20 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1RA_0LG1LA_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_116_21 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LA1LF_0RB0LC_0LE---_1LA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_116_22 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LB1LF_0RB---_1RD0LA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_116_23 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_1LF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_116_24 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA1LD_1LE0LA_1RF1LD_1LB0RB_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
