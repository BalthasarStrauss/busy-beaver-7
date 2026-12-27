(* BEC7_423.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 423) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_423_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1LD0LF_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_423_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RG0LE_1LA0LF_---1LE_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_423_02 : ~halts (TM_from_str "1RB1LD_1RC1LE_1RD---_1LE0LD_1RF1LD_0RG0RF_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_423_03 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_---0LF_1LC0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_423_04 : ~halts (TM_from_str "1RB1LE_0LC1RG_1RA1LD_1LC---_0LF0LE_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_423_05 : ~halts (TM_from_str "1RB1LE_0RC---_0LD0LC_1RE0RG_0RF1LA_1LD1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD0RC_1LE0LG_0LF1RA_1RD1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_423_06 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD0RC_1RE0RC_1LF0LG_1LA0LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_423_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LF_1LE1RD_0LF0LE_0RA1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0RF_1RE1LD_0RF0RE_0LA1RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_423_08 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RA1LD_0LE---_0RB1LE_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=0001 *)
Lemma bec7_423_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RE1LA_0RA0RB_1LG0LF_0LE---_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E D B [1] [0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1000 *)
Lemma bec7_423_10 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RB_0LF0LA_1LD0LG_1RC0RA_---0LC") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;1;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_423_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0LC_0LD1LE_1LG1LF_0LE1LA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_423_12 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1LA_1RG1RA_---1LC_1LF0LC_0RF0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_423_13 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RD_1LE1RC_1LA0LE_1RG0RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LD_1RE1LC_1RA0RE_1LG0LC_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_423_14 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LB1RG_0LF1LF_0LA1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_423_15 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_0LA0RC_0LF0LC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_423_16 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0RC_0LA1LE_1LF1LD_0LG---_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_423_17 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0RC_0LA1LE_1LF1LD_0LG---_1RF0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_423_18 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LE1LB_1LG1RF_0LA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_423_19 : ~halts (TM_from_str "1RB1LF_0LC---_1RD0RD_1RE1LD_0LA0RE_0LG1RD_0LC0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_423_20 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1LG_1RE0RD_0RF0LB_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD1RG_1LE0LD_0LF0RB_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G A [1] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_423_21 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LF_1LE---_1LC0LA_1LA1RG_0LE1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_423_22 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RC_1LE0LE_0LA1LE_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_423_23 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RG_1RE0RC_1LB1RD_1LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0LG_1LE0LC_1RB1LD_1RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_423_24 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD0RB_1RE1RB_1LA---_0LA0LG_0LA0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.
