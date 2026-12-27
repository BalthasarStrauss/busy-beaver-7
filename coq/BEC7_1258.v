(* BEC7_1258.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1258) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1258_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---1LE_0LF1RB_0RB0LG_1LC1RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1258_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LF0LG_1RB1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1258_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1258_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1LF1LG_1LD1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1258_04 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_0LG0LE_1LF0LB_1RC1LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1258_05 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_---0LE_1RF0LG_1RC1LF_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1258_06 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LG1LE_0RF0RA_---0LG_1LB0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1258_07 : ~halts (TM_from_str "1RB1LE_1LC0LA_1LD0LB_1RB0RG_0LF1LA_1RG---_1RD0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1258_08 : ~halts (TM_from_str "1RB1LE_1LC0LB_1LD1LB_1RE---_1RF0LE_0RF0RG_0LA0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1258_09 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD0LC_1RD1LA_0RB0RC_1RG1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD0RC_1LD1RA_0LB0LC_1LG1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1258_10 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1LD_1LF1LD_0LG---_0LE1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1258_11 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD---_1LE1RF_1LA0LE_1RD0RG_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD---_1RE1LF_1RA0RE_1LD0LG_1LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1258_12 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RB_0LA1LB_1RC0LE_0RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LB_0RA1RB_1LC0RE_0LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1258_13 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0RG_0LF0RE_1LD0LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1258_14 : ~halts (TM_from_str "1RB1LF_0LB1LC_1LD1RE_1RC1LF_1RB0RE_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1258_15 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE0LF_1RC0LG_1LA0LA_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1258_16 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0RE0RD_0LA1LA_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_1258_17 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LD0RD_1RE---_1LA1LE_0LE0LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1258_18 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LA0RG_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1258_19 : ~halts (TM_from_str "1RB1LF_0RC1RE_0RD1RA_1LA1RB_1RD1RB_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_0LD1LA_1RA1LB_1LD1LB_0RA0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1258_20 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LC_1RE0RD_0LF1LC_0LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1258_21 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RD0LC_0RD1RE_1LF0RD_1LA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1258_22 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD1LC_1RE0RD_0LF1LG_0LA1LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1258_23 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RD0LC_0RD0RE_0LF0LC_1LA---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1258_24 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LA1RF_1RG0RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RA1LF_1LG0LB_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
