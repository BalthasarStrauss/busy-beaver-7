(* BEC7_807.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 807) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_807_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RC_1RA0LE_0LF1LE_1LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_807_01 : ~halts (TM_from_str "1RB1LE_1LC---_1LD1LC_0LE1LG_1RF0LD_0RF1RG_0RA1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_807_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RF_0LB1LA_1LF---_0RC1RF_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_807_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RD_1LA0LE_1LD0LF_0RB1LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_807_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD1RC_0LG0RB_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_807_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA1RC_0LF0LD_0LG0LE_---0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_807_06 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD---_1LA0LE_0LD0RF_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_807_07 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1LD_1LF0LD_0LG1LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_807_08 : ~halts (TM_from_str "1RB1LF_0LC1LF_1LD1LB_0LE0LB_0RF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=11 *)
Lemma bec7_807_09 : ~halts (TM_from_str "1RB1LF_0LC1RG_1RB0LD_1RE---_1LA1LE_0LE0LF_0RB0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat E G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_807_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0RC0RD_1RC1RB_0RB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA0RD_0LC0LD_1LC1LB_0LB0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_807_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0RE0RF_0LB0RD_0LD0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E D [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_807_12 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD0LE_1RE0RD_1LA1RC_0LF1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LA_1LD0RE_1LE0LD_1RA1LC_0RF1RG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_807_13 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE1LD_1RF0LA_1RB1LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_807_14 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RB_1RE1RB_1LF1LF_1RG0LF_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_807_15 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RC_1LE---_1RA0LF_0RG1LD_0LE1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_807_16 : ~halts (TM_from_str "1RB1LG_0RC0RD_1RD1LC_0LE0RG_1RF1LE_1LA0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_807_17 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0RB_0LE0LF_1RC0RC_1LA---_0LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_807_18 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RB_0LE0RE_1LF1LA_---1LC_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_807_19 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_0LE0RD_1LF---_0RG0LG_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_807_20 : ~halts (TM_from_str "1RB1LG_1LC1LF_0RF1LD_1RE1LD_0LB0RE_0LG0RD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_807_21 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB1LE_0LA1LD_1RF0LE_0RF0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_807_22 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LD1LE_0LA1LC_1RF1LE_1RC0RF_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_807_23 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD0RC_0LE1RC_1LA1LE_1LB0LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_807_24 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD1RC_1RE0RC_1LF1RE_0LA0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_0LD1LC_1LE0LC_1RF1LE_0RA0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
