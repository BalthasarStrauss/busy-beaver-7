(* BEC7_366.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 366) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_366_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF0LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_366_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_0LF1LA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_366_02 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RG1RF_1RB1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LG1LF_1LB1LC_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_366_03 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RG_1LE0LD_1LF---_0RG0LA_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LG_1RE0RD_1RF---_0LG0RA_0LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_366_04 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RE1LD_0LB0LF_1RB1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_366_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LF_0LA0RD_1LC0LG_1RD0RB_---0LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_366_06 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD1LC_0LA0RG_1LF---_1LB0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_366_07 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LC0RB_0LF1LA_0LA---_1LG1LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_366_08 : ~halts (TM_from_str "1RB1LE_1LC---_1LD1LC_1RE0LC_1LG0RF_0RE1RD_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_366_09 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LF1LD_0LE---_1LA1RG_0RA1LB_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_366_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD1LC_1RD1RA_1LA0LE_1RG0RB_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_366_11 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RB_0LA1LB_1RC0LE_0RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LB_0RA1RB_1LC0RE_0LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_366_12 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_1RG1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_366_13 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LF_0LD1RB_0LG0RB_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_366_14 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RC_0LA1LD_1LG1LF_0LB0RC_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_366_15 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1RB_0LA---_1LA0LE_0RG0RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD1LB_0RA---_1RA0RE_0LG0LA_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_366_16 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RG1LD_1LE0LF_1RC0LG_1LA0LA_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_366_17 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LD1LC_1RE1RF_1RB0RE_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_366_18 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1LA0LD_0RE0RA_0LB0LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_366_19 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD1RC_1LE0RB_1LB1LA_0LG0RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C [1;0] [0;0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_366_20 : ~halts (TM_from_str "1RB1LF_0RC0LF_0RD1LC_1LE1RD_0RA0LE_1LG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_0LD1RC_1RE1LD_0LA0RE_1RG---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_366_21 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_0RE1LD_0LF1RG_1LA---_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_366_22 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0RB_1LE1RB_1LF1LE_0LA0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_366_23 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0RB_1RE0LG_1LF1LE_0LA0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_366_24 : ~halts (TM_from_str "1RB1LF_0RC1LB_1LA1LD_1RE0LD_0RE1RC_0LB0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
