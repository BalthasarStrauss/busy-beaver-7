(* BEC7_046.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 46) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_046_00 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LE_1LF1LE_---1LD_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_046_01 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RD0LB_0LE1LD_1RF0LA_1RG---_0RC0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat D G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_046_02 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LD0RE_---1LA_1LF1RE_1LE0RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RD0LE_---1RA_1RF1LE_1RE0LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_046_03 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LD_1LA1LF_0RC0RF_0LG0RE_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_046_04 : ~halts (TM_from_str "1RB1LD_1LC0LG_1LF0RD_0LB1RE_0LA0RE_1RE1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_046_05 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RA_1LE0RF_0LA0LE_0RG1RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LA_1RE0LF_0RA0RE_0LG1LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_046_06 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LA0RC_---1LE_1LF0LB_0LA1LF_1LF0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_046_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LF_0LA1LE_0LG1RC_1RB1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_046_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF0LG_1RB0RE_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_046_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1LA0LF_---1LG_1RB0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_046_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_1RD0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_046_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1RF0LG_1RG1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_046_12 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_---0LE_1LF1RG_1RC---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_046_13 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_---1LE_1RD0LF_1LG0LB_1LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_046_14 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD1RG_1LA0LD_0RF0RA_1LD0RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RD1LG_1RA0RD_0LF0LA_1RD0LE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_046_15 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_0LE0RD_0RA0LF_1LC0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_046_16 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD1LC_0LA0RD_1LF---_1RC0LG_0LB1RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_046_17 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RB_1RA---_0LA1LF_0RA0LG_0RE0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_046_18 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RF_0LA1RD_1LA1LF_1RC0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_046_19 : ~halts (TM_from_str "1RB1LE_1LC---_0LE1LD_0LB1LC_1RF0LA_1RG1RB_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_046_20 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LC1LD_1RE1RB_---1RF_0RG0RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0RC1RD_1LE1LB_---1LF_0LG0LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_046_21 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD---_1LA0LE_1LD0LC_1RE0RG_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_046_22 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0RA_1LE---_1RA0LC_1LA0LG_1LF0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_046_23 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD---_1RE0RD_1LA1RG_0LF1LG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD---_1LE0LD_1RA1LG_0RF1RG_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_046_24 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RB_1LE1LD_1RE0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
