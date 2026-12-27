(* BEC7_1546.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1546) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1546_00 : ~halts (TM_from_str "1RB0LC_1LC---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1546_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LC1LD_1RB1RF_1LA1RE_1LC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RC1RD_1LB1LF_1RA1LE_1RC0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1546_02 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA1RD_0LE1LD_0LF0LG_1RC---_0RB1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1546_03 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LA0LC_1RG0RE_1RD1RF_0RD---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_1RA0RC_1LG0LE_1LD1LF_0LD---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1546_04 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LE1LD_1LE0LG_1LA1LE_1LA0RF_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1546_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1RC_1LA0LD_1RF1RE_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1LC_1RA0RD_1LF1LE_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1546_06 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_0LE0LG_1RF0LE_0RF1LA_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1546_07 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LG1LA_1LE1LD_1RF0LE_0RF0RB_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1546_08 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_0LF1LE_1LF0LG_1LA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1546_09 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RF0LD_1LE1LB_0LB---_0RF1RG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1546_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RB_0LA1LE_1LC---_0LE1RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LB_0RA1RE_1RC---_0RE1LG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1546_11 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RF_1LE0RD_0LB1LE_1LG0LC_0LA---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=10 *)
Lemma bec7_1546_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LD1LB_0LA1LD_0RB1RF_1RE0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_0RD1RB_0RA1RD_0LB1LF_1LE0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D A [0] [0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1546_13 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB---_1LG0LF_0RC1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1546_14 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RE1LD_1LC0LF_1RA0RB_---0LG_1LB1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1546_15 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1RA1LB_1LA1LG_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=00 d1=01 *)
Lemma bec7_1546_16 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA0LD_1RE0LG_1LA0LE_0RB---_1LG1RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1546_17 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0LF_1LA1LE_1RC0LD_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1546_18 : ~halts (TM_from_str "1RB0LE_0RC0RB_0RD---_1RE0LD_0LF1LE_1RA0LG_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1546_19 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1RA_1RE1LC_0LF0RE_0RD1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1546_20 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RG_1LA0LD_0LF1LA_1RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1LG_1RA0RD_0RF1RA_1LG0RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1546_21 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_0RF0LG_0LB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1546_22 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_---1LG_0RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1546_23 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LE_---0RF_0LG1LF_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1546_24 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RC_1LA1RC_1LG0LF_1LB0LB_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
