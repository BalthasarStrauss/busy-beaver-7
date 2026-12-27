(* BEC7_1116.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1116) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1116_00 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD0RC_0LD1RE_1LB0RE_---0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C D [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1116_01 : ~halts (TM_from_str "1RB0LA_1RC1RE_0LD1LE_1RE1LA_1RB0RF_0RG1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LE_0RD1RE_1LE1RA_1LB0LF_0LG1LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1116_02 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD1LE_1LC1RG_1LA0LE_0RF1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1116_03 : ~halts (TM_from_str "1RB0LB_0LC1RE_---0LD_1LA1RF_1RB0RE_1LG0LF_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1116_04 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0RB_1LE1RC_0RE1RA_1LG---_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LF_1LD0LB_1RE1LC_0LE1LA_1RG---_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1116_05 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LA1LC_---1RE_1RF0LE_0RF1RG_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1116_06 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RD1LB_1RB0RE_1RC0RE_0RG0LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1116_07 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LF1LD_1LE0RG_1LC0LA_1RA1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1116_08 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LE0LD_0RE---_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1116_09 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LC_0LE---_0LF0LG_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1116_10 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LD_1LE0RD_0LF1LE_1RC1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=11 *)
Lemma bec7_1116_11 : ~halts (TM_from_str "1RB0LD_0LC---_1LG1RD_0RE1RA_0RF0RE_1LC1RC_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC---_1RG1LD_0LE1LA_0LF0LE_1RC1LC_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G A [0;1] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_1116_12 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RD0LD_1RE1LG_0LF0RE_0RB1LB_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1116_13 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD1RB_1LE1RD_1LF0LE_0RC0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD1LB_1RE1LD_1RF0RE_0LC0LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1116_14 : ~halts (TM_from_str "1RB0LD_1RC0LB_0LD0RC_0RA1LE_1LF1LA_1LG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1116_15 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LB1LA_1RE0LG_1RF1LE_1RC0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1116_16 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1116_17 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LF_---1LE_0RE1LA_1RG1LF_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1116_18 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LA1LD_1LE1LC_1LA1LE_0RG1RA_---0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1116_19 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LE1LB_1LA1LG_0RB0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=100 *)
Lemma bec7_1116_20 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0LA_0RE0RB_1LF1RG_1LA0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0RA_0LE0LB_1RF1LG_1RA0RA_0RC---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat D A (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;0;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1116_21 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1LC_1LA0RD_0LF1LG_---0LG_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1116_22 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1LG0LF_1LE---_0RC1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1116_23 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RC1LD_1LE1LB_1LA0LG_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1116_24 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE0LD_0LB1LA_1LG1RF_1LC0RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
