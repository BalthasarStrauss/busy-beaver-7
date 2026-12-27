(* BEC7_1125.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1125) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1125_00 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RC1RD_0RA1LE_1LF0RE_0LF1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_1LC1LD_0LA1RE_1RF0LE_0RF1RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1125_01 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1RG_1LE0LE_1LF1LD_0RC1LB_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1125_02 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0LC_1LE0LA_1LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1125_03 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RB_0RE0RF_---1LC_0RG1RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LB_0LE0LF_---1RC_0LG1LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1125_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_1LG0RF_0LE0RF_0RC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1125_05 : ~halts (TM_from_str "1RB1LD_1LC---_0RF1RA_1LE1RD_1LC0LE_0RG1RC_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_0LF1LA_1RE1LD_1RC0RE_0LG1LC_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1125_06 : ~halts (TM_from_str "1RB1LD_1LC---_1LE1LD_1LE1LB_1RF0LC_0LA0RG_0RF1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1125_07 : ~halts (TM_from_str "1RB1LD_1LC1RA_1RF0RA_0LE0LC_0RF0LE_1RG---_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_1LF0LA_0RE0RC_0LF0RE_1LG---_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1125_08 : ~halts (TM_from_str "1RB1LD_1LC1RG_---0RD_0LB0LE_1LF0LE_1LA0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1125_09 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD0RG_0LE1LE_1LA---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1125_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LD_0LF1LE_1RB1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_1125_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RG1RF_0LG---_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LG1LF_0RG---_0LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_1125_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG0RF_1RG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG0LF_1LG---_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D D [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1125_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RF0LF_0LF1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1125_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1125_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LF0LG_1RB1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1125_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_0RF0LG_0LB1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1125_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG1LE_0LF---_0RB0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1125_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_0LF1LG_0RB1LC_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1125_19 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LG1LE_0LF---_1RA0LA_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1125_20 : ~halts (TM_from_str "1RB1LD_1RC1RC_0LA0RC_1LF1LE_0LF---_1RG0LB_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1125_21 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RC_1LA1RG_0LF0LE_0LA0RB_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LC_1RA1LG_0RF0RE_0RA0LB_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1125_22 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1LC_0LA0RD_1LF---_1LC0LG_0LB1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1125_23 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RG_0LG0LE_0LF1LE_1LB---_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1125_24 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RB_0LA1LB_1RC0LE_1RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LB_0RA1RB_1LC0RE_1LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
