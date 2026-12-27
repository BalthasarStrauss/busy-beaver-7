(* BEC7_674.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 674) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=010 *)
Lemma bec7_674_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA0LE_0RE1LF_1LD1RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_674_01 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_0LE0RD_1LF0RB_1RE0LG_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_674_02 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RD0RC_0LE1LD_1RF1LB_1RC0LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_674_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RF_1LA1LE_0LC0LC_0LE0RB_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_674_04 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD0RB_1LB1LE_1LF1LC_---0LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_674_05 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD---_0RE0RB_0LF0LC_0LA1RF_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_674_06 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RB_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_674_07 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LB1LE_0LG1RE_1RF1LE_1RC0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_674_08 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RD_1RE1RD_1LF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LD_1LE1LD_1RF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_674_09 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LE1LD_0LB0LG_1RF1LE_0RA0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_674_10 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RC_0LE0LD_0RA0LF_1LE1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1LC_0RE0RD_0LA0RF_1RE1LE_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D E [0] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_674_11 : ~halts (TM_from_str "1RB1RA_0RC1RE_1RD0RG_0LB1RC_1LF0LE_0RA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LE_1LD0LG_0RB1LC_1RF0RE_0LA0RE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_674_12 : ~halts (TM_from_str "1RB1RA_1LC---_1LF0RD_1LE1RD_0LF0LE_1RG1LF_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_1RF0LD_1RE1LD_0RF0RE_1LG1RF_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_674_13 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LD1LB_0RE0RG_0RA1RF_---1RD_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RB_1RD1RB_0LE0LG_0LA1LF_---1LD_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_674_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RA0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LA0LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_674_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0RA1RF_1LD0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0LA1LF_1RD0LG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_674_16 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG1LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_674_17 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---1LA_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---1RA_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_674_18 : ~halts (TM_from_str "1RB1RA_1RC0LF_0LD0RE_1LB1LD_1RC0RC_---1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_674_19 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD1LF_1LE1RD_0LF0LE_0RA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LG_1LD1RF_1RE1LD_0RF0RE_0LA1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_674_20 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD0LC_1RE0RF_1RA1RF_0RD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD0RC_1LE0LF_1LA1LF_0LD0RG_1RC---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_674_21 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RD1RC_1LE1RA_1LF0RD_1RC0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0LD1LC_1RE1LA_1RF0LD_1LC0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_674_22 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1RF_---1LE_1RC0LE_0RG0LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1LF_---1RE_1LC0RE_0LG0RG_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_674_23 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RB_1RA0RB_1LF---_0LA0LG_0RE0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_674_24 : ~halts (TM_from_str "1RB1RC_0RC1RG_1RD1RA_1LE0RB_---1LF_1RD0LF_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_1LD1LA_1RE0LB_---1RF_1LD0RF_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
