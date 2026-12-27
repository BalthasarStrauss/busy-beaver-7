(* BEC7_1274.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1274) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1274_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RC_0LF1RE_1RB1LE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1274_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RF_1LA0LE_1RB1LF_1LG0LA_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1274_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RG_1LE0LA_1LA1LF_---0LD_1RC1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1274_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_0RD0RC_1LA0LA_1RF---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_0LD0LC_1RA0RA_1LF---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1274_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_1LF0LE_1LA0LD_1RC0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD1LF_1RF0RE_1RA0RD_1LC0LB_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1274_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LA0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1274_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1RB0LF_0LG1LE_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1274_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LB0LE_1RF0LG_1RG1RD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1274_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1274_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RC0LE_1LF0LG_1RB1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1274_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1274_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_1LF0LG_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1274_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1RC0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1274_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LF0LE_1RB0LF_0LG1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1274_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LB0LF_1LD1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1274_15 : ~halts (TM_from_str "1RB1LE_0LC---_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1274_16 : ~halts (TM_from_str "1RB1LE_0LC0RB_1LF1LD_1LE0RA_1LA0LE_1RD1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1274_17 : ~halts (TM_from_str "1RB1LE_0LC0RB_1LF1RD_0RE0RG_1LA0LE_1RD0LA_1RC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1274_18 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RD0RC_1LA0LE_0LD0RG_1RC1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1274_19 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_0LA0RD_1RA1LF_1RC0LG_0LF0LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1274_20 : ~halts (TM_from_str "1RB1LE_1LC---_1LD1RC_0LE0LD_1RF0RG_1RE0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RD1LC_0RE0RD_1LF0LG_1LE0LA_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1274_21 : ~halts (TM_from_str "1RB1LE_1LC---_1LD1RC_0LE0LD_1RF0RG_1RE0RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RD1LC_0RE0RD_1LF0LG_1LE0LA_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_1274_22 : ~halts (TM_from_str "1RB1LE_1LC0LD_0LE1LD_0LB0RG_1RF0LE_0RF0RA_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1274_23 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB0RG_1RF0LE_0RF0RA_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_1274_24 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB0RG_1RF0LE_0RF0RA_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [0;1] [0;0] [1] [0] 5000%N. Qed.
