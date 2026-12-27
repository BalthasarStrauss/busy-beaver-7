(* BEC7_1891.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1891) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1891_00 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0LD_---0RF_1RB1LG_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RB0RD_---0LF_1LB1RG_0LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1891_01 : ~halts (TM_from_str "1RB1RC_1RC---_1RD1RA_1LE0RG_0LE0LF_1RA0LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1LD1LA_1RE0LG_0RE0RF_1LA0RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1891_02 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_0RF1LE_1RC0LE_0RG1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_0LF1RE_1LC0RE_0LG1LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1891_03 : ~halts (TM_from_str "1RB1RC_1RC1RC_0RD0RF_0RE1RD_1LF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LC_0LD0LF_0LE1LD_1RF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1891_04 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RA1LC_1LE0RG_0RF1RE_1LB1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RB_1LA1RC_1RE0LG_0LF1LE_1RB1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1891_05 : ~halts (TM_from_str "1RB1RD_0RC---_0LD0RB_0LE0RD_0RG0LF_1LG1LF_1RA0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1891_06 : ~halts (TM_from_str "1RB1RD_1LC---_1LF1LD_1RE0RD_0RB0RA_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1RF1RD_1LE0LD_0LB0LA_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1891_07 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LC_0RF1LE_1LB1RE_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RC_0LF1RE_1RB1LE_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1891_08 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA1LE_1LC0RF_---1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA1RE_1RC0LF_---1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1891_09 : ~halts (TM_from_str "1RB1RD_1RC0RF_0RD---_1LE0RD_0LE1LA_1RG0LA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0LD---_1RE0LD_0RE1RA_1LG0RA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1891_10 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE---_1LA0LF_1LE1LG_1LE0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1891_11 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LA0RF_0LG1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1891_12 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD0RC_1LE1RD_1RA0LF_0LG1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1891_13 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1LG_---1RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1RG_---1LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1891_14 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_0LA1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_0RA1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1891_15 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_1LC1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_1RC1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1891_16 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD---_1LE0RD_0LE1LA_0RG1RC_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0RD---_1RE0LD_0RE1RA_0LG1LC_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1891_17 : ~halts (TM_from_str "1RB1RE_0LB0RC_1RD0RE_1RE1RD_1LF1RB_---1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0LC_1LD0LE_1LE1LD_1RF1LB_---1RG_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G A [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1891_18 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1LD_1LC0LD_1LA1RA_0RG0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LF_0LA1RD_1RC0RD_1RA1LA_0LG0LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1891_19 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RA0LB_1LC0RF_0LB1RC_1RD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RD_1LA0RB_1RC0LF_0RB1LC_1LD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1891_20 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RD_1LB0RE_1RF0RA_1RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_1RD1LD_1RB0LE_1LF0LA_1LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1891_21 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_1LE0LD_0RA1RF_1LD1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LB_1RE0RD_0LA1LF_1RD1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1891_22 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LA0RD_---1RC_1RF0RE_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1RC_1RA0LD_---1LC_1LF0LE_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1891_23 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1RA0RG_0RF1LF_0LD1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1LA0LG_0LF1RF_0RD1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1891_24 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LB_1RB0RF_0RG0RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RB_1LB0LF_0LG0LD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
