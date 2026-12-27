(* BEC7_2069.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2069) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2069_00 : ~halts (TM_from_str "1RB1LC_1LA0LC_1RD0LB_1RG0RE_1RG1RF_0RG---_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_1LD0RB_1LG0LE_1LG1LF_0LG---_1RC1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2069_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LE_0RC---_1LF1LE_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2069_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LE_0LF1LE_---1LD_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2069_03 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD1LC_---0RE_0RF1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD1RC_---0LE_0LF1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2069_04 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LD_0LE1LD_1RF1LE_0RG0RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_2069_05 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_1LE0RE_0RD0LF_1RB1RD_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2069_06 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_1LA0LG_1RF0RE_0LD1RB_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2069_07 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RB_1LA0RE_0RG1RF_---0RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LB_1RA0LE_0LG1LF_---0LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_2069_08 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RC_1LA0RE_0RF1RD_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LC_1RA0LE_0LF1LD_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2069_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RF_1LE0RA_0LE0LA_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LF_1RE0LA_0RE0RA_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E A [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_2069_10 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD0RB_0LE1LA_1LF1LC_0LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2069_11 : ~halts (TM_from_str "1RB1LD_1LC1RA_1RF0RA_0LE0RC_1LB0LE_---0RG_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_1LF0LA_0RE0LC_1RB0RE_---0LG_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2069_12 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RA_0LE0RE_0RF1RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LA_0RE0LE_0LF1LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2069_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0RF_1LA1LE_1LG1LF_0LC1RB_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2069_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1RE_0LA1LC_0LG1RF_0LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2069_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RG1RF_0RE1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LG1LF_0LE1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2069_16 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RB_1LA0LD_1RC1RF_1RG0RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LB_1RA0RD_1LC1LF_1LG0LB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2069_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RA0LE_1LF1LG_0LD0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2069_18 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_1LB0LE_1LB1RD_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2069_19 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD0RC_0LE0LA_1LF---_1LA1RG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2069_20 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1RE0LD_0LB1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1LE0RD_0RB1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2069_21 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0LE0LF_1LA0LG_1LA1RF_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_2069_22 : ~halts (TM_from_str "1RB1LE_0LC1RG_1LD0LC_1LE---_0LF0LE_1LA1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_2069_23 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1LC_0LA0RD_1LF---_1RC0LG_0LB1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2069_24 : ~halts (TM_from_str "1RB1LE_1LC---_1LD1RC_0LE0LD_1RF0RC_0RG0RA_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RD1LC_0RE0RD_1LF0LC_0LG0LA_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
