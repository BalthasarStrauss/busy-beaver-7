(* BEC7_1266.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1266) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1266_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LC_1LA0LG_1LC1RF_1RE---_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RC_1RA0RG_1RC1LF_1LE---_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1266_01 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RC_0LA1LD_1LF0RE_0LB1LB_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1266_02 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RC_1LA1RD_0LF1LE_1LG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1266_03 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0LE_1RG1LC_0LA1RF_0RB0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0RE_1LG1RC_0RA1LF_0LB0LC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1266_04 : ~halts (TM_from_str "1RB0LF_0LC0LA_0LD0RC_1RE1LB_1RC1LE_---1LG_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1266_05 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RE1LD_1LC1LA_1RG0LF_---0LG_1LB0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1266_06 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RF1LD_1LA0LG_0RE0RA_---1RC_1RB0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1266_07 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RC_0LD0LE_1RF1LE_1RG0RG_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LC_0RD0RE_1LF1RE_1LG0LG_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1266_08 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LC0LD_0LE1LG_1RF1LD_0RB0RA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1266_09 : ~halts (TM_from_str "1RB0LF_0RC1LA_0LD0RC_0RE1LA_1RC1LE_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1266_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA0RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1266_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RE1LA_0LC0RD_1RD1LE_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1266_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_1RE1LB_0RG1RA_1LA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1266_13 : ~halts (TM_from_str "1RB0LF_1LC1RA_---1LD_1LE0LF_0RD0LG_1LA0RA_0LA1LB") c0.
Proof. solve_becpos7_vm 1000%N 2%nat F A (@nil Sym) (@nil Sym) [1;1] [0;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1266_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD---_1RE0RC_1LF0LB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD---_1LE0LC_1RF0RB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1266_15 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LC_1RE1RA_1LA---_1LC1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0RC_1LE1LA_1RA---_1RC1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1266_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LE_---1RG_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1266_17 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LG_---1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1266_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1LB_0LF---_1LG0RG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1266_19 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD---_1LE0RD_0LB1LE_1LE1LG_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1266_20 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RC_0RE0RE_1RF---_1LA0LG_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1266_21 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RF1RD_0RE---_1LA0RF_1RE1RF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LC_0LF1LD_0LE---_1RA0LF_1LE1LF_0RA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1266_22 : ~halts (TM_from_str "1RB0LG_0LC1RD_0LC1LA_1LE0RE_0RF1RE_1LC0RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LD_0RC1RA_1RE0LE_0LF1LE_1RC0LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1266_23 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LE1LD_1LC---_0LF0LE_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G A [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1266_24 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RF_1RE1LG_1LF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LF_1LE1RG_1RF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
