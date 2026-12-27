(* BEC7_1419.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1419) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1419_00 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0RG0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0LG0RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1419_01 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0RG1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0LG1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1419_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LA0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1419_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1RA0RG_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1LA0LG_0LC1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1419_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RE0RF_0RG---_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LE0LF_0LG---_0RC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1419_05 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LC0LD_1RE1LD_1RA0RA_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0RC0RD_1LE1RD_1LA0LA_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1419_06 : ~halts (TM_from_str "1RB1RA_1RC0RA_1RD1RG_1LE1RC_1RD0LF_0RB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1LD1LG_1RE1LC_1LD0RF_0LB0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1419_07 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0RB---_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LB---_1LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1419_08 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0RA_1RE---_1LB0RG_0LB1LE_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1LD0LA_1LE---_1RB0LG_0RB1RE_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=01 d1=1 *)
Lemma bec7_1419_09 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD1RC_0LE0LD_0RA1LD_0RG---_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LF_1RD1LC_0RE0RD_0LA1RD_0LG---_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [0;1] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1419_10 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_0LB1LE_1RF1LE_1RG0RF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1419_11 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RF1LD_0LE---_1LB0LE_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1419_12 : ~halts (TM_from_str "1RB1RC_0LC---_0RE1LD_1RA1RF_0LD1RE_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_0LE1RD_1LA1LF_0RD1LE_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_1419_13 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RA_1LE1LC_1RF0LC_0RD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LA_1RE1RC_1LF0RC_0LD1LG_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] [0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1419_14 : ~halts (TM_from_str "1RB1RC_0RC1RA_0LD0RD_1LE0RF_0LF0LE_0RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LA_0RD0LD_1RE0LF_0RF0RE_0LG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1419_15 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LE0RD_0RC---_0RA1LB_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1RE0LD_0LC---_0LA1RB_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1419_16 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_0RE0RE_1RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_0LE0LE_1LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1419_17 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA0LF_1LE0RE_1LF1RE_---1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA0RF_1RE0LE_1RF1LE_---1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1419_18 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1LE0RE_1RF1RE_1LG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1RE0LE_1LF1LE_1RG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1419_19 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RA0LD_1LE1LG_0RF---_0RB1LB_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1419_20 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RC_1RE1LG_1LF0RE_0LF1LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LC_1LE1RG_1RF0LE_0RF1RA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1101 *)
Lemma bec7_1419_21 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD0RA_1RE0LE_0RA1LF_0LD1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD0LA_1LE0RE_0LA1RF_0RD1LG_---1LC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1419_22 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RE0RE_1RF0RE_1RG1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LE0LE_1LF0LE_1LG1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1419_23 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RD1LB_1RA0RD_1LB1LF_0LG0LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1419_24 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1RC_1LE0RD_0LE1LA_0RG---_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD1LC_1RE0LD_0RE1RA_0LG---_0LB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.
