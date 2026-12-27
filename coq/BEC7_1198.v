(* BEC7_1198.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1198) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1198_00 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0LG_1LF1LE_0LF0LC_0RC0RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1198_01 : ~halts (TM_from_str "1RB0RA_1RC1LE_1LD0LG_1LF1LE_---0LC_0RC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1198_02 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_0RD0LE_0LF1LC_1LB---_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1198_03 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LE_1LF0LE_1LG1LC_1RA1LD_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_1198_04 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0RF1LE_1LD0LE_1LG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_0LF1RE_1RD0RE_1RG0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1198_05 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0LD_1RA1LC_0LG1LF_---0LE_1LA1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1198_06 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0LE_1LF0LE_1LD1LC_1RA1LD_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1198_07 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LC0LD_1LE1LF_1RA1LD_0LG0RB_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=3 qL=- d1=100 *)
Lemma bec7_1198_08 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LD0RA_1LE0RB_0LF0LC_1RA0LG_1RB---") c0.
Proof. solve_becpos7_vm 1000%N 3%nat E B (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;0;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1198_09 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RA1RD_1LF0RE_0RD---_0LF1LC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1LA1LD_1RF0LE_0LD---_0RF1RC_0RE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1198_10 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0LE_1LB1LG_1RF0LE_0RF0RC_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=0001 *)
Lemma bec7_1198_11 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD0RA_1LE1RA_1LB0LE_0LB1LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_1LD0LA_1RE1LA_1RB0RE_0RB1RG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E [1] [0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1198_12 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LA1RE_0RE---_1LF0RC_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LD_1RA1LE_0LE---_1RF0LC_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_1198_13 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1RG_1LE1RC_0RC0LF_1LD0LE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1LD1LG_1RE1LC_0LC0RF_1RD0RE_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1198_14 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RE1LD_0RA0LB_1RF1LE_0LC0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1198_15 : ~halts (TM_from_str "1RB0RC_1LC0RC_1LE0LD_1LB---_1RF1LB_1RG0RF_0RA0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1198_16 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_0LB0RF_1RA0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_0RB0LF_1LA0LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1198_17 : ~halts (TM_from_str "1RB0RC_1RC0LG_0RD0RA_1LE---_1LF0LG_1RA1LE_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1198_18 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RA1LC_0RE1RD_1LF1RE_0LC0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LG_1LA1RC_0LE1LD_1RF1LE_0RC0RF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1198_19 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LG_1RE1LD_1LF0RE_1RF0LA_1LC1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1198_20 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE0LG_1RF---_1LD0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1198_21 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1198_22 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LA1RC_1LE1RD_1LA0LE_0RC0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_0RA1LC_1RE1LD_1RA0RE_0LC0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1198_23 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RD1RF_---0LG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LD1LF_---0RG_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1198_24 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD1RC_0RE0LD_0LB0RF_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD1LC_0LE0RD_0RB0LF_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.
