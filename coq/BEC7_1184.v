(* BEC7_1184.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1184) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1184_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LA0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1184_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LF0LG_1LB0LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1184_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LE0LE_1RB0LF_1LG1LE_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1184_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LD0LE_0LB1LA_1RG1LF_1LE---_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1184_04 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LF0RA_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1184_05 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RC_1LA1RG_0LF0LE_0LA0RB_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LC_1RA1LG_0RF0RE_0RA0LB_1LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1184_06 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0LC0LE_0LF1LE_1RA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1184_07 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RC_0LE1LD_1LA1LF_1LC0LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1184_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_0LD1RA_1LA1LB_1RF0LE_0RF0LC_---1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1184_09 : ~halts (TM_from_str "1RB1LE_1LC---_1LD1RC_1LE0LD_0RF0RG_1RC1RE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RD1LC_1RE0RD_0LF0LG_1LC1LE_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1184_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LF0LD_0LE0LG_1LA0RC_1RA0RF_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1184_11 : ~halts (TM_from_str "1RB1LE_1LC1RC_1LA0RD_0RC0RB_---1RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LC_1RA0LD_0LC0LB_---1LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1184_12 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RC_0LE0LD_1RF0RC_1RG0RA_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LC_0RE0RD_1LF0LC_1LG0LA_0RF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=011 *)
Lemma bec7_1184_13 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD---_0RE0RG_1LF1RF_0LB1LA_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1184_14 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB0RG_0LF1RE_0LA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1184_15 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA1RC_0LB0LF_---0LG_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1184_16 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD1LC_0LG0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1184_17 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA1RG_0LF1LB_1LD0LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1184_18 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE0LF_1RC1RA_1LA0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1184_19 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE1LD_0RB0LA_1LG---_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1184_20 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RD1LC_1RA0LE_1RF0LF_1LA0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1184_21 : ~halts (TM_from_str "1RB1LF_0LC0RF_1LE1LD_0LC0LB_1RA---_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1184_22 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LE_1LC1RE_1RA---_1LA1LG_0RG0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1184_23 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RD1LC_0LE0RD_1RC1RF_1LB0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1184_24 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RD1LC_1RE0RD_0LF0RG_0LA1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
