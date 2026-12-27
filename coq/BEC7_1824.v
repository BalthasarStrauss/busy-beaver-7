(* BEC7_1824.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1824) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1824_00 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0LE_1LG1LC_1RF1LE_0RB0RF_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1824_01 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LB1LD_1LB0RE_1LA1LG_1RD0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1824_02 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RC_1LE0LD_0RF1RC_1RB1RE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LC_1RE0RD_0LF1LC_1LB1LE_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1824_03 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_1LE0LD_0RF0LF_0RG1RF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_1RE0RD_0LF0RF_0LG1LF_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1824_04 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_1LF0LE_0RF1RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_1RF0RE_0LF1LG_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1824_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RE_0LB1LC_1RA1RF_0LG0LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1824_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LD0LE_1RE1LF_1LE1LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RD0RE_1LE1RF_1RE1RA_0LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1824_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RD_1RA1RE_1LF0RE_0LF0LD_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LD_1LA1LE_1RF0LE_0RF0RD_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1824_08 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LA_0LF0LB_1LG0RE_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1824_09 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1LF_0LB1LE_1RC1LA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1824_10 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0LE_1LE0RC_1RF1LD_0LB0RG_1RA0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=01 *)
Lemma bec7_1824_11 : ~halts (TM_from_str "1RB---_1RC1LE_0LD0RG_1LA1LD_1LB1RF_1LE0LF_1RB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1824_12 : ~halts (TM_from_str "1RB---_1RC1LE_0LD1RG_0LA1LB_0LF0LE_1LB1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1824_13 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RA_0RC0RB_1LF1RG_1LD0LF_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LA_0LC0LB_1RF1LG_1RD0RF_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1824_14 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RD_0RF1LE_0LD0LE_0LG0RG_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0RD1LD_0LF1RE_0RD0RE_0RG0LG_0LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1824_15 : ~halts (TM_from_str "1RB0LA_0LC1RB_0RE0RD_1RE---_1LF1RC_1LG0LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_0LE0LD_1LE---_1RF1LC_1RG0RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=11 *)
Lemma bec7_1824_16 : ~halts (TM_from_str "1RB0LA_0LC1RD_---1LD_0LE0RG_1LF1LF_1LA0LB_0RD0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1824_17 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LC0LD_1RE0LF_1RB0LG_---1LD_1RA1LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1824_18 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RD_0RE1RG_1LF---_1LA0RA_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LD_0LE1LG_1RF---_1RA0LA_0RG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1824_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RE_0RG1RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LE_0LG1LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1824_20 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RD_1LA1RE_1RB0RF_---0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LD_1RA1LE_1LB0LF_---0LA_0RD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1824_21 : ~halts (TM_from_str "1RB0LA_1LC---_0LD1LC_1RE0LC_0RF0RA_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0RD1RC_1LE0RC_0LF0LA_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1824_22 : ~halts (TM_from_str "1RB0LA_1LC---_1LG1LD_0RE0LG_1RF1RE_1LG0RC_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1RG1RD_0LE0RG_1LF1LE_1RG0LC_0LD1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1824_23 : ~halts (TM_from_str "1RB0LA_1LC0LD_---1LA_0RE1RD_0RG1RF_1RG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_---1RA_0LE1LD_0LG1LF_1LG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1824_24 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RE0LD_1LA1RG_1RG0RF_0RC0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_1LE0RD_1RA1LG_1LG0LF_0LC0LD_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
