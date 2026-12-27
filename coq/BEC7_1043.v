(* BEC7_1043.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1043) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=100 *)
Lemma bec7_1043_00 : ~halts (TM_from_str "1RB0LE_1LC1RE_---0LD_1LA0LF_1RA0RE_1LG0LC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_---0RD_1RA0RF_1LA0LE_1RG0RC_1RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B C D [1] [0] [1;0;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1043_01 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RF_1LE1RG_0LA1LD_0RD0RA_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LF_1RE1LG_0RA1RD_0LD0LA_0LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1043_02 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RC_0LA0LG_0RA0LF_1LG1LF_0RD0RE") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1043_03 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD0LF_1LE0LG_0LA1LD_0RG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_0LD0RF_1RE0RG_0RA1RD_0LG0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A D [1;1] [1;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1043_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RA0LA_0RF1LF_1RG0LA_1LF---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1043_05 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RG_1LA0LD_0LF1LA_1RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1LG_1RA0RD_0RF1RA_1LA0RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1043_06 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_0RF1LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1043_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LB_1LA1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1043_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB0RE_1LF0LG_1LA0RA_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1043_09 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_0LF1LG_0RB0LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1043_10 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE0RG_1LF1LA_0LA1LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1043_11 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD0RC_1RE1LA_1RC1LE_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1043_12 : ~halts (TM_from_str "1RB0LF_0LC0RC_0LD0RC_1RE1LA_1RC1LE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1043_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RA0LD_0RB1LE_1LC0LG_1LA0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1043_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RA0LD_0RB1LE_1LC0LG_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1043_15 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_0RD1LA_1RB0RE_1RB0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1043_16 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0RB_1RC1LE_1LA0LB_1LC1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C B [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1043_17 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LC_1RE1LD_0LA0RE_0LB1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1043_18 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0LD_0LC1LB_0RB1RF_1RG0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0RD_0RC1RB_0LB1LF_1LG0LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1043_19 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1RE_0LA---_1LD0LG_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1043_20 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LE0RD_1RG0RC_1RF0LD_1LA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F D C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1043_21 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_0RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1043_22 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RB1RF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1043_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LD1LA_---1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1043_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0RD_0LG1LA_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
