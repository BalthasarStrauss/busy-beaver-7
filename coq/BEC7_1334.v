(* BEC7_1334.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1334) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1334_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1RB0RD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1LB0LD_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1334_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_1RB1RF_1RB0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_1LB1LF_1LB0LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1334_02 : ~halts (TM_from_str "1RB0LA_1LC---_1RE1LD_0LC0LE_0RF1RG_0RA0RE_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1334_03 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_0LC0RE_0RF---_1RG1LA_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_0RC0LE_0LF---_1LG1RA_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1334_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD1LA_0RB1RE_1RF1RG_1RB1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD1RA_0LB1LE_1LF1LG_1LB1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1334_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RF1RD_0RG0LE_1RC1LA_1RB1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1LF1LD_0LG0RE_1LC1RA_1LB1LC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1334_06 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LF1RD_0RE0RD_1LA1RE_1LG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1334_07 : ~halts (TM_from_str "1RB0LB_0LC1LF_1LE1LD_1LE---_1RF0LC_0LA0RG_0RF1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1334_08 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RD_1LE1RA_1RB0LE_0RG1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LF_1RD1LD_1RE1LA_1LB0RE_0LG1LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1334_09 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0RB_1LE1RC_0LF1RA_1LG---_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LF_1LD0LB_1RE1LC_0RF1LA_1RG---_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1334_10 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RD---_1RD1RE_1LF0RG_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_1LD---_1LD1LE_1RF0LG_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1334_11 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LF1LD_0LE0RD_1RF1LA_1RD1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1334_12 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LE1LD_1LB---_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1334_13 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0RC_0LD1LA_0LB0RF_0RG1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD0LC_0RD1RA_0RB0LF_0LG1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1334_14 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD0LF_1RE1LD_1RB0RE_1LG1LC_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1334_15 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1LC_1RE1LG_1RF---_0RB0RF_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1334_16 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1LF_1RE1RA_0LC1LG_1LA0LE_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1334_17 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LA_1RE1RF_1RB1RC_---0RB_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD0RA_1LE1LF_1LB1LC_---0LB_1LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1334_18 : ~halts (TM_from_str "1RB0LC_1LC0LB_1LD0LB_1RE0RF_1RG0RD_0RE---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RB_1RD0RB_1LE0LF_1LG0LD_0LE---_1RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1334_19 : ~halts (TM_from_str "1RB0LC_1RC0RD_0LB0LG_1LE1RD_1LA1RF_1RE0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LD_0RB0RG_1RE1LD_1RA1LF_1LE0LF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1334_20 : ~halts (TM_from_str "1RB0LC_1RC1LC_1RD0LA_1LB0LE_1RF0LE_0RF1RG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1334_21 : ~halts (TM_from_str "1RB0LC_1RC1LC_1RD1LF_1LE0RD_0LB1LE_0RA0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1334_22 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LF0LE_0RC1LD_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1334_23 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RB1LD_1LC0LA_0RG0RF_1RB0RC_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1334_24 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LC1RD_1RF1LE_---1LA_1RG0RC_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0RC1LD_1LF1RE_---1RA_1LG0LC_1RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
