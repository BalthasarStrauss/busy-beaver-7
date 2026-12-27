(* BEC7_619.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 619) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_619_00 : ~halts (TM_from_str "1RB0RD_1LC1LG_1LD1RC_0LE0LD_0RF0RB_1RG---_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1RD1LC_0RE0RD_0LF0LB_1LG---_0LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_619_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_---0RD_1LE1RD_1LA0LE_0RG0RD_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_---0LD_1RE1LD_1RA0RE_0LG0LD_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_619_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RD0LD_1LE1RD_1RA0LE_1RA0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_0LD0RD_1RE1LD_1LA0RE_1LA0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_619_03 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LB_1LF0RF_1LG0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_619_04 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_1RB1LE_0LG0LF_1LA0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_619_05 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0RB_0LE1LD_0LG1LC_1RC1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0LB_0RE1RD_0RG1RC_1LC1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_619_06 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LD0LD_1RE0LB_1RF0RA_1RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RG_1RD0RD_1LE0RB_1LF0LA_1LG---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_619_07 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RA_0RA0LG_1RF0LD_1LD1RE_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LA_0LA0RG_1LF0RD_1RD1LE_1RC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G D [0;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=01 d1=1 *)
Lemma bec7_619_08 : ~halts (TM_from_str "1RB0RE_1LC---_0LC0LD_1LE1LD_1RA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RC0RD_1RE1RD_1LA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C D [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_619_09 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LD1LB_0LE---_1RF0LE_0RF1RG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_619_10 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RD0LC_1LB1RD_1LG1RF_1RG---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LD0RC_1RB1LD_1RG1LF_1LG---_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_619_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_1RE1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_1LE1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_619_12 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LG_0LF0RF_1RD0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RG_0RF0LF_1LD0RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_619_13 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1RG_1RA1RF_0RA---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1LG_1LA1LF_0LA---_1RC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_619_14 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD0LB_1LE1RF_1LC1RG_---0RG_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_0LD0RB_1RE1LF_1RC1LG_---0LG_1LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_619_15 : ~halts (TM_from_str "1RB0RE_1RC0RE_0RD0RG_1RE---_1LF1RE_0LA0LF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_0LD0LG_1LE---_1RF1LE_0RA0RF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_619_16 : ~halts (TM_from_str "1RB0RE_1RC0RE_1RD0RG_0LB---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_1LD0LG_0RB---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_619_17 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD---_1LA1RB_1RG1LF_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD---_1RA1LB_1LG1RF_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_619_18 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD0LA_1LA0RG_1LF1RE_0LC0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD0RA_1RA0LG_1RF1LE_0RC0RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_619_19 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0RG_1RB0LE_1RG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0LG_1LB0RE_1LG0LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_619_20 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_1LE0RG_1LC0LE_1RD1RG_1LE1RA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;1;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_619_21 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE1LD_1LC0LB_0LF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_619_22 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RE1RD_---1RC_1LF0RA_1LG0RB_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0LE1LD_---1LC_1RF0LA_1RG0LB_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0111 *)
Lemma bec7_619_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RA0LD_1LE1RB_1RF0LC_1RD1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LA0RD_1RE1LB_1LF0RC_1LD1LG_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F D (@nil Sym) (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;1;1] [0;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_619_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LE1RE_1LF1LF_0RG0RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RE1LE_1RF1RF_0LG0LB_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
