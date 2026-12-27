(* BEC7_1586.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1586) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1586_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0LC0LG_1RF---_0RD1RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_0RC0RG_1LF---_0LD1LA_0RA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1586_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1RC_0RB0LD_0LE0LF_1RG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1LC_0LB0RD_0RE0RF_1LG1LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1586_02 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD1RC_0RE0LD_0LB1RA_0RA0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD1LC_0LE0RD_0RB1LA_0LA0LG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1586_03 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD0LC_0RD1RE_0RA1LC_1RA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_1RD0RC_0LD1LE_0LA1RC_1LA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1586_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LC0LD_1RA1RE_1LC0RG_0RE1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RC0RD_1LA1LE_1RC0LG_0LE1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1586_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB0RE_1LF---_1RA1LG_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_0RB0LE_1RF---_1LA1RG_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1586_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_1RF---_1LG0RC_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_0RB1LE_1LF---_1RG0LC_0LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1586_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_1RF0RG_0LE0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_0RB1LE_1LF0LG_0RE0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1586_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE0LE_0RA1RB_1RB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0RE_0LA1LB_1LB1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1586_09 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE1RD_---0RE_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_0RE1LD_---0LE_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1586_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LC0RA_---1RG_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RC0LA_---1LG_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1586_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RB1LD_1LE0LD_1RA1RC_1RE0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0LB1RD_1RE0RD_1LA1LC_1LE0RF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1586_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1LD_1LE---_1LB0LE_0LD0RA_0RB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1586_13 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RC_0RE0LD_1LC1RB_---1RG_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LC_0LE0RD_1RC1LB_---1LG_1LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1586_14 : ~halts (TM_from_str "1RB0RG_0LB1LC_1LD1RC_0RE0LD_0LC1RF_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1RD1LC_0LE0RD_0RC1LF_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=01 d1=1 *)
Lemma bec7_1586_15 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD1LF_0RE1RC_1LB0RE_---1RA_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD1RF_0LE1LC_1RB0LE_---1LA_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B C [0;1] [1;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1586_16 : ~halts (TM_from_str "1RB0RG_0LC---_0RD1RD_1LE1RC_0LF1LE_1RG0LE_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0LD1LD_1RE1LC_0RF1RE_1LG0RE_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F E [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1586_17 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD1RA_0RE1RG_1LF---_1LB1RF_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_0RD1LA_0LE1LG_1RF---_1RB1LF_1LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1586_18 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RD_1LE1RA_0LE0LF_1RB0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LB_1RD1LD_1RE1LA_0RE0RF_1LB0RF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1586_19 : ~halts (TM_from_str "1RB0RG_0RC1LF_0RD0RA_1RE1RD_1LB1RA_0LE0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RF_0LD0LA_1LE1LD_1RB1LA_0RE0RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1586_20 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1RF_0LE0RB_1LB1LC_1RB0LA_1LD---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D B (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1586_21 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RA_1LF0LE_0RF1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LA_1RF0RE_0LF1LB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1586_22 : ~halts (TM_from_str "1RB0RG_0RC1RC_0RD---_1LE1RD_0LF0LE_1RA1LF_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LC_0LD---_1RE1LD_0RF0RE_1LA1RF_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1586_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0LD_1LE0LD_0RE1LF_1LB---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0RD_1RE0RD_0LE1RF_1RB---_1RC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1586_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LE0RE_1LF---_0LG1RC_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RE0LE_1RF---_0RG1LC_0LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
