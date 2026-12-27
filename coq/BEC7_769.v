(* BEC7_769.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 769) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_769_00 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RA1LC_1LE0LG_1LF---_1LA0LD_0RD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_769_01 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RD1LC_1RA0LB_0RF1RA_1RG---_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_0LD1RC_1LA0RB_0LF1LA_1LG---_1LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_769_02 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RE0RA_1LC---_1RF0RC_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_1LE0LA_1RC---_1LF0LC_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_769_03 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RF0RD_1LE1RD_1LA0LE_---1RG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0LF0LD_1RE1LD_1RA0RE_---1LG_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_769_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1RA_1RE0LD_0RB1RE_---1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1LA_1LE0RD_0LB1LE_---1LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_769_05 : ~halts (TM_from_str "1RB0RD_1RC0LA_0RD1RG_1LE0RA_0RF---_1LG0LF_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F A C [0;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_769_06 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE0RA_1LF0LG_1LA0LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_769_07 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LF_1RF---_1LG0LF_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_769_08 : ~halts (TM_from_str "1RB0RE_0LC0RF_1RE1RD_1RC0LD_0LF0LA_0RG1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LF_1LE1LD_1LC0RD_0RF0RA_0LG1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_769_09 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1LC_1RA0LC_0RA1RD_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_769_10 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LC1LD_1RA1LG_1RA1LF_0LE1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_769_11 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1RA1LD_0RF1RE_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1LA1RD_0LF1LE_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_769_12 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RE1LD_0LB1LG_1RF1LE_0LG0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_769_13 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LG1RD_1RC1LA_---0RF_1RC1RG_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RG1LD_1LC1RA_---0LF_1LC1LG_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_769_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LA_1LD1RF_0RG0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RA_1RD1LF_0LG0LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_769_15 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD0RC_0RE1LE_1RG1LA_---0LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_769_16 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD1LC_1RE0LC_1RG0RF_1RA1RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD1RC_1LE0RC_1LG0LF_1LA1LD_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F C (@nil Sym) (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_769_17 : ~halts (TM_from_str "1RB0RF_0LC---_1RD1RC_1RE0RE_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LD1LC_1LE0LE_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_769_18 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0LC_1LE1RA_1LC1RF_1LG0RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0LD0RC_1RE1LA_1RC1LF_1RG0LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_769_19 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RD_1LE1RA_1RB0LE_---0RE_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LD_1RE1LA_1LB0RE_---0LE_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_769_20 : ~halts (TM_from_str "1RB0RF_0RC1RE_0RD1RC_1LE---_1LA1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LE_0LD1LC_1RE---_1RA1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_769_21 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0RC_0LD0LE_1RA1LA_0RG0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD0LC_0RD0RE_1LA1RA_0LG0RC_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_769_22 : ~halts (TM_from_str "1RB0RF_1LC---_0RD0LC_1LE1RA_1LC1RF_1RG0RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LD0RC_1RE1LA_1RC1LF_1LG0LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_769_23 : ~halts (TM_from_str "1RB0RF_1LC---_0RF1LD_1LE1RD_1LC0LE_1RA0RG_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LF1RD_1RE1LD_1RC0RE_1LA0LG_1RF0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_769_24 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RA1LD_1LE---_1LC0LC_1LG1RF_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0LA1RD_1RE---_1RC0RC_1RG1LF_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
