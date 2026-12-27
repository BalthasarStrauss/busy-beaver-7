(* BEC7_157.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 157) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_157_00 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0LC_1RE1LA_---0RA_1RB0RG_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0RC_1LE1RA_---0LA_1LB0LG_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_157_01 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RE_1LB1LC_0RC0LF_1LG0LF_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_157_02 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD1RG_1RE1LF_1LB1LE_---0LB_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_157_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RC_1LG1LE_0LF---_1RC0LA_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_157_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RC_1LA0RE_1LG1LF_0LE0LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_157_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RG_1LA0LD_0RF0RG_1LC---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LG_1RA0RD_0LF0LG_1RC---_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_157_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LF0LG_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_157_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1RD0LF_---1LG_1LB0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_157_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LF0LG_1RB0LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_157_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LA0LF_0LG1RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_157_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RF0LE_1RD0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_157_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_157_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RC_1LE1RD_1RA0LF_0LG1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_157_13 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1RE0LD_1RC0RC_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1LE0RD_1LC0LC_1LF0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_157_14 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_---0LF_1RG0LG_0LC0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_157_15 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1LD_1RE0LD_0RE1RF_1LG0RF_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_157_16 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LB_1LE0RD_0LA0LF_1LG0LF_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_157_17 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LE_1LD0LE_1LA1LF_0LG0RF_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_157_18 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RC_0LE1LD_1LA1LF_1LC0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_157_19 : ~halts (TM_from_str "1RB1LE_0RC0RG_0RD0RB_1LD0LE_0LA1LF_0RC1LA_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_157_20 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_0LC1LB_0RF1RE_1RG0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA0RD_0RC1RB_0LF1LE_1LG0LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_157_21 : ~halts (TM_from_str "1RB1LE_1LC0RC_---1LD_1RA0LD_0LC0LF_1RG0RF_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_---1RD_1LA0RD_0RC0RF_1LG0LF_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_157_22 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RG0LD_0RE0LC_1RF0RC_1RB1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LG0RD_0LE0RC_1LF0LC_1LB1LD_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_157_23 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_0LA1LD_1LF0RA_1RD0LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_157_24 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_0RG0RE_1LG1RF_0LA1LF_0LF0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
