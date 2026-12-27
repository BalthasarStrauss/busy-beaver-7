(* BEC7_1791.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1791) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1791_00 : ~halts (TM_from_str "1RB1LC_1LA---_0RD0RA_1LE1RD_0LF0LE_1RF0RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_0LD0LA_1RE1LD_0RF0RE_1LF0LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1791_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LD_1RE1LD_---1LF_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1791_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RD0RE_---1LB_0RF1RC_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0LD0LE_---1RB_0LF1LC_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1791_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0LD_1LF1LE_---1LD_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1791_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LE_1RB---_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1791_05 : ~halts (TM_from_str "1RB1LC_1LC1RA_0RD0LC_1LB1RE_---0RF_1RA0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LA_0LD0RC_1RB1LE_---0LF_1LA0LG_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1791_06 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1791_07 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LD0RC_0RB1LE_0LF1LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1791_08 : ~halts (TM_from_str "1RB1LC_1RC1LG_1LD0LF_1LE0LD_1RF0LB_---1RG_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1791_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_0LD0RG_0LF1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1791_10 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LD0LC_1LE0RE_1RF1RB_---1RG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_1RD0RC_1RE0LE_1LF1LB_---1LG_1RD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1791_11 : ~halts (TM_from_str "1RB1LD_1RC---_0LD0RD_0RG1RE_1LF0RE_0LF0LA_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0RD0LD_0LG1LE_1RF0LE_0RF0RA_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1791_12 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RG_1LE0RC_0LA0LF_0LE0LG_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1LD1LG_1RE0LC_0RA0RF_0RE0RG_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1791_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD0RC_1LE1RF_0LG1RB_---1RE_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1791_14 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_---0LE_1RF0LG_1RC1LF_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1791_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RF1RE_0RG1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LF1LE_0LG1LE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1791_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG1RF_0RE1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG1LF_0LE1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1791_17 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RB_0LE0LD_1RF1LA_0RB---_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD1LB_0RE0RD_1LF1RA_0LB---_0RG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1791_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF1LG_1RB1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1791_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1LA1RD_1RB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1791_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_1RD0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1791_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LF0LG_1LB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1791_22 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_0RC0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1791_23 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LC0LE_1LF0LG_1RB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1791_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1RF0LG_0LA1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
