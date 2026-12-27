(* BEC7_2027.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2027) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2027_00 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LD0RC_0RB1LE_0LF1LC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2027_01 : ~halts (TM_from_str "1RB1LC_1RC1LG_0RD1LA_1LB0LE_1RF1LE_1RD0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2027_02 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RB_1LA0RE_1RF1RD_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LB_1RA0LE_1LF1LD_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2027_03 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LD_0LE1LD_1RA0LF_---1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2027_04 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RE1RD_1LA0RC_1LF---_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LB_1LE1LD_1RA0LC_1RF---_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_2027_05 : ~halts (TM_from_str "1RB1LD_0RC0RA_1LD1RF_1LE1RG_1LB0LE_1RA---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LA_1RD1LF_1RE1LG_1RB0RE_1LA---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_2027_06 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LD_1LA1LF_0RC0RE_0LG0RF_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2027_07 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RD0LC_0LB1RE_1RF0RG_0LE0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_0LD0RC_0RB1LE_1LF0LG_0RE0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_2027_08 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RG_1LB1LE_1LA---_1LB0LB_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2027_09 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RG_---1LE_1LA1RA_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2027_10 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RC_0RF1LE_1LF0LB_0LA1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2027_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_---1LE_1RB1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2027_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RE0LE_1RB0LF_0LG1LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2027_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RF0LE_1LF0LG_1LA1LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2027_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2027_15 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0RF1LE_0RA1LG_---0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2027_16 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RF1LD_0LE0LG_1LA0LE_1RB---_1LF1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2027_17 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RF1LD_1RA0LG_1LA0LE_1RB---_1LF1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_2027_18 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_1LC0LF_1LC0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_2027_19 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_1LF0LE_1LG---_1LC1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_2027_20 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LG1LA_1RB0RD_1LF0LE_1LC1LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2027_21 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1LC_0LA0RD_1LF---_1RC0LG_0LB0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2027_22 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD0RB_0LA0RG_1LF---_1LC0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_2027_23 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1LA_0LA0RD_1LF0LE_1LD0LG_---1RD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2027_24 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD1RF_1LE1RG_1LA0LE_0RG---_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD1LF_1RE1LG_1RA0RE_0LG---_1LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
