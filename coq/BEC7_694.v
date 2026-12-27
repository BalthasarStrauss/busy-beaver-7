(* BEC7_694.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 694) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_694_00 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1RC_1LA---_1RB1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD1LC_1RA---_1LB1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_694_01 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LC1LD_1RA1RF_---1RD_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0RC1RD_1LA1LF_---1LD_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_694_02 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1LF0LA_1LD0LG_0LA0RF_---0LC") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E F (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_694_03 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD1LF_0LA0RD_---0RF_1LC0LG_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_694_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1LD_0LF0RE_1RB1LE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_694_05 : ~halts (TM_from_str "1RB1LF_0LC---_0LE1LD_1LE0RG_1RF0LC_1RA1RF_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RE1RD_1RE0LG_1LF0RC_1LA1LF_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_694_06 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RE1LD_0LC0LF_1RB1LE_1LG0LA_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_694_07 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RB_1RE1RG_1LA1RB_0LA0LF_1LF0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C D [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_694_08 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_0RE1LG_0LF---_1LA1LG_0LE0RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_694_09 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LA0RF_0RG0RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RA0LF_0LG0LB_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_694_10 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LA1RD_1RE0RD_1RC1RG_1LA0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RA1LD_1LE0LD_1LC1LG_1RA0RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E F A [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_694_11 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RB_1LE0RD_0LE0LA_0RG0LA_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LB_1RE0LD_0RE0RA_0LG0RA_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_694_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0RG---_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_694_13 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RC_1LA0LD_1RA1RG_0RB1RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LC_1RA0RD_1LA1LG_0LB1LD_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_694_14 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RE_1LA0LD_1RB0RF_1RC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LE_1RA0RD_1LB0LF_1LC1RG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_694_15 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD1RG_1LE1RC_---1RA_1RD0LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD1LG_1RE1LC_---1LA_1LD0RG_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_694_16 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_694_17 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_0LE1RD_0LG1LA_0LA1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_694_18 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0RG_0RE---_1LF0RE_0LF1LA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LC_1LD0LG_0LE---_1RF0LE_0RF1RA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_694_19 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0LC_1RE1LC_0RA0RE_1RA0LE_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_694_20 : ~halts (TM_from_str "1RB1LG_0LC---_1LD1LC_1RE0LC_1LA0RF_0RE1RD_0RC1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_694_21 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LB0LE_1RA0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_694_22 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1RC0LE_0LF1RG_1RC---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_694_23 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD---_1LE0RD_0LB1LF_1LE1RA_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_694_24 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1RA_0LE0RE_1LA0LF_1LE0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD1LA_0RE0LE_1RA0RF_1RE0RD_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A F F (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.
