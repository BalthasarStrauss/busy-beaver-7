(* BEC7_1657.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1657) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1657_00 : ~halts (TM_from_str "1RB1LF_0LC0RB_0LG1LD_1LE1LG_0RA0LD_1LA---_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1657_01 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_0LE---_1RA1RC_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1657_02 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RE1LD_1LE0LF_1RB---_1RG0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1657_03 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RC1LA_1RE0LG_1RB1RC_1LB---_1LD0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1657_04 : ~halts (TM_from_str "1RB1LF_0LC1LA_1LB1RD_0RE0RG_1RC0RD_0LA0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F E D [0;1] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1657_05 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD0LB_1LA1LG_0RB0RE_1RA0LC_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1657_06 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RD1LC_1RE0RD_1LA0LC_0LG1LA_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1657_07 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD0RB_0LE0RG_0LB1LA_0LA0LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1657_08 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD1RC_1LE0RB_1LB0LB_0LG---_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1657_09 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD1RC_1LE0RB_1LB1LA_0LG1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1657_10 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD0RB_1RE1RB_1LA---_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD0LB_1LE1LB_1RA---_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1657_11 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0RB_1LE1LF_1LD0LF_0LA1RG_---0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=01 *)
Lemma bec7_1657_12 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RC_1RE0RC_1LF1RD_1LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0LC_1LE0LC_1RF1LD_1RA0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D G A [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1657_13 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LF0LD_1LA1LG_---1LB_1RG0LC_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1657_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD1RC_0RB0LD_0RF0LB_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD1LC_0LB0RD_0LF0RB_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1657_15 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LD0RD_1RE0LD_0RB1RE_---1RG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_0RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=010 *)
Lemma bec7_1657_16 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LD_1LE1RG_0LF0LB_0RC1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RD_1RE1LG_0RF0RB_0LC1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B B B [1] [0] [0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1657_17 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LB_1RE1LD_0LC0RE_1LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1657_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LG_---0LE_1LC0LF_1LA0LA_1LA1RA") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1657_19 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_0RG1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_0LG1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1657_20 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0RC_0LE0RB_0LA---_0LG1LF_0RE0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1657_21 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_1RB1RE_1LA0LG_---0RE_1LE0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1657_22 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LG0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1657_23 : ~halts (TM_from_str "1RB1LF_1RC1RA_0RD---_1RE0RD_1LA1RG_0LF1LG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LA_0LD---_1LE0LD_1RA1LG_0RF1RG_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1657_24 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1LE---_1RF1LG_0LG1RA_1LA0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.
