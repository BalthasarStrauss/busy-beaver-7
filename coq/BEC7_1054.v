(* BEC7_1054.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1054) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1054_00 : ~halts (TM_from_str "1RB1LD_1LC1LE_0LG1RA_1LA0LD_0LG1RF_1RE0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1054_01 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RC_1LE0RC_1RG0LF_0LE1LD_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1LD1LC_1RE0LC_1LG0RF_0RE1RD_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F D [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1054_02 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1LF1LE_0LB---_1RC1LG_1LF1RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1054_03 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RC_0LA1LE_1RF0LB_0LA1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1054_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RC_0LF0RE_1RB1LE_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1054_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF1LG_0LG1LG_1RA0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1054_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RG0LE_1RF0LG_0RA1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1054_07 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_0LE1LD_1LB0LF_1RG1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1054_08 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0LE0RA_1LF1RG_0RD---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1054_09 : ~halts (TM_from_str "1RB1LD_1RC1RE_0RD0RC_1LA0LA_0RF---_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_0LD0LC_1RA0RA_0LF---_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1054_10 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0RE0LF_1LC0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1054_11 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_1LB0LF_0LE0LG_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1054_12 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RF_0LA1LF_1LA1LF_1RC0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1054_13 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1LF_0LA0RG_1LB---_1LC0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1054_14 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0RC_1LA1RC_1LF0LG_1RA---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1054_15 : ~halts (TM_from_str "1RB1LE_1LC1RA_1LD0LC_1LE1LB_0RE0RF_---1RG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1RD0RC_1RE1RB_0LE0LF_---1LG_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1054_16 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD0RC_0LA1LD_1LF1LD_0LG---_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1054_17 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RG_0RB0LE_1LA0LF_1RD0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LG_0LB0RE_1RA0RF_1LD0RE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1054_18 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RE1LA_1RF0RA_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_1054_19 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD1RF_0LG1LA_0RB0LD_---1RE_1RC0RE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D B (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1054_20 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RC_0LE0RB_0LA0LF_1LG0LE_1RB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1054_21 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RE_0LB0LF_---0LG_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1054_22 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA1LE_0LF0LA_1RB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1054_23 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1RC_1LG1RB_1LB0LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1054_24 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RD0RD_1RE1LD_0LA0RE_0LB1LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
