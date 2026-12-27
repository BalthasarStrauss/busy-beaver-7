(* BEC7_1708.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1708) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1708_00 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LD1RC_0RB0LD_1LA0RF_1RC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LE_1RD1LC_0LB0RD_1RA0LF_1LC0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1708_01 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LC1RD_1LA0RE_1RF1RD_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RC1LD_1RA0LE_1LF1LD_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1708_02 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LF0RA_1LA---_1RG0RB_1LA0LE_1LF1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat D E B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1708_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LD0LA_0RG1LE_1LC0LF_0LE---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_0RD0RA_0LG1RE_1RC0RF_0RE---_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E F [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1708_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_0LF0LE_0RD1LE_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1708_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LC0LA_1RC1RF_0RG1RC_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1708_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_1LA0LE_1LA0LF_1LC0LG_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1708_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0RE_1LA0LA_0LA0LF_1LE1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1708_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LB0LF_1RC1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1708_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RA0LE_1RB0LF_0LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1708_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RA0LE_1LF1LG_0LD1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1708_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1708_12 : ~halts (TM_from_str "1RB1LE_0LC1RD_0RE0RD_0RB---_1LF1RE_1LG0LF_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_0LE0LD_0LB---_1RF1LE_1RG0RF_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1708_13 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_0LD0LE_1RF1RC_1RG---_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_0RD0RE_1LF1LC_1LG---_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1708_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LE0LD_0LC1LB_0RF1RG_1LE1RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0RE0RD_0RC1RB_0LF1LG_1RE1LA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1708_15 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LD0LC_1LA1LD_1RG1RF_1RD0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1RD0RC_1RA1RD_1LG1LF_1LD0LE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1708_16 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_0LD0RA_1LF0RG_1LG1RE_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LC_0RD0LA_1RF0LG_1RG1LE_1LC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1708_17 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1LD_1LF1RD_0LG---_0LE1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1708_18 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA1LB_0LG0LF_1RC0LB_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1708_19 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD0RB_0LG0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1708_20 : ~halts (TM_from_str "1RB1LF_0LC1LF_1LD1LB_1LE0LB_0LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1708_21 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LD_0LF1LC_1LA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1708_22 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF1RG_0LA1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1708_23 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD1LC_1RE0RD_0LA0LF_0LB0RD_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1708_24 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD---_1LE0RD_0LB1LE_1RE0LG_0LC0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.
