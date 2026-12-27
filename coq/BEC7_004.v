(* BEC7_004.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 4) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_004_00 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RE1LD_0LB---_1RF1LE_0RG0RF_0LA0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_004_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD0RG_1LF0LA_0LD---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_004_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1LD_0LF1RA_1RB1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_004_03 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0LG_1LA0RF_---1LD_0RD1RC_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_004_04 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1LE0LG_0LF1RF_1LA0LD_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_004_05 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RD1LC_0RE0RD_1LA0LA_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_004_06 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LC1RD_1LB0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LF_1RC1LD_1RB0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_004_07 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RE_1LE0RD_0LE0LA_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LE_1RE0LD_0RE0RA_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_004_08 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RC_1LE0RD_0LE0LF_1RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD1LC_1RE0LD_0RE0RF_1LB1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_004_09 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RE0LD_0RB1LF_1RA0LA_---0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_004_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD0RA_1RE1LF_1RF---_0LD0LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_004_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RB_1RE1RD_0LF0LG_---1LE_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_004_12 : ~halts (TM_from_str "1RB1RA_0LC1LG_0LE1LD_0LC0LB_1RF1LE_0RA0RF_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_004_13 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LA1RF_1RG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RA1LF_1LG0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_004_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1LA0RG_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1RA0LG_0LC1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_004_15 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0LG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0RG_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_004_16 : ~halts (TM_from_str "1RB1RB_0RC1RA_1LD1RF_1LE0RE_1RB0LE_---1RG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LA_1RD1LF_1RE0LE_1LB0RE_---1LG_0RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_004_17 : ~halts (TM_from_str "1RB1RC_0LA0LF_1LD---_1LE0LD_1RF0RG_1RA1RG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1RD---_1RE0RD_1LF0LG_1LA1LG_0LE0RC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_004_18 : ~halts (TM_from_str "1RB1RC_1LA---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_004_19 : ~halts (TM_from_str "1RB1RD_1LC1RC_1LA0RC_1RG1LE_---0LF_0LG1LD_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_004_20 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LB0LF_---1LG_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_004_21 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LE_---0LF_1LA1LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_004_22 : ~halts (TM_from_str "1RB1RF_0RC---_0RD0LC_1LE1LF_1LC1RE_1RG0RF_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD0RC_1RE1RF_1RC1LE_1LG0LF_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_004_23 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LA1RC_1RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RD_1RA1LC_1LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_004_24 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1RC_0LE0LD_1RE0RF_1LG1RA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RD1LC_0RE0RD_1LE0LF_1RG1LA_0RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
