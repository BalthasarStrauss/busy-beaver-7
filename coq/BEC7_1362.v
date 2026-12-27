(* BEC7_1362.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1362) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1362_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE0LD_1LB0RC_1RG0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE0RD_1RB0LC_1LG0LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_1362_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1LE---_1LF0LF_1LA0LE_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G G [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1362_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD1LB_0RE0LC_1RE0RA_---1LG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD1RB_0LE0RC_1LE0LA_---1RG_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1362_03 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD1LC_0LE0RD_0RB1LF_1LB1LA_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1362_04 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RB_0LE0LD_1LA1LC_1RE1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LB_0RE0RD_1RA1RC_1LE1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1362_05 : ~halts (TM_from_str "1RB0RF_1RC1LB_0RD0RE_0LE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_0LD0LE_0RE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1362_06 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD0RB_1LE1RD_0RC0LE_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD0LB_1RE1LD_0LC0RE_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1362_07 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0RB_0LF0LE_0LD1LC_0RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0LB_0RF0RE_0RD1RC_0LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E C [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1362_08 : ~halts (TM_from_str "1RB0RG_0LC1RD_1RB1LC_1RA0LE_1LD1LF_---0LD_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1362_09 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LB1RD_1RE0RF_1LF0RA_0LB1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1RB1LD_1LE0LF_1RF0LA_0RB1RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1362_10 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA0LE_1LE1RA_0LF0LB_1RD0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA0RE_1RE1LA_0RF0RB_1LD0RF_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B F (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1362_11 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA1RC_0RE0LF_1LF---_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA1LC_0LE0RF_1RF---_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1362_12 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0RB_0LD1LE_0LF1RC_1RA---_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0LB_0RD1RE_0RF1LC_1LA---_1RD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1362_13 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1RD_1RD0RC_1LF1LE_0RA0LE_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LE1LD_1LD0LC_1RF1RE_0LA0RE_0RD1LF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C E (@nil Sym) (@nil Sym) [0;1] [1;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=01 *)
Lemma bec7_1362_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE0LD_0LC0LF_1RF0RF_1RF1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE0RD_0RC0RF_1LF0LF_1LF1LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=0111 *)
Lemma bec7_1362_15 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RE0LD_0LC1RB_1RF1LA_1RA0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_0LE0RD_0RC1LB_1LF1RA_1LA0LB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [0;1] [0;0] [0;1;1;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1362_16 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RD1LE_0RE1RF_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LD1RE_0LE1LF_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1362_17 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD1LC_0LE0RD_0RC1LF_1RA1LB_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1362_18 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD1RC_1LE0LD_0RF0LD_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD1LC_1RE0RD_0LF0RD_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1362_19 : ~halts (TM_from_str "1RB0RG_1RC1LA_1LD1RC_0RE0LD_1LC1RF_0RA0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RA_1RD1LC_0LE0RD_1RC1LF_0LA0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1362_20 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD1RG_0RF1LE_1LD0LE_---1RB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD1LG_0LF1RE_1RD0RE_---1LB_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1362_21 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RF_1LE1RD_1LA0LE_0RA---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LF_1RE1LD_1RA0RE_0LA---_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1362_22 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA1RD_1RE0RF_1LC---_0RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA1LD_1LE0LF_1RC---_0LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1362_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0LE1LD_0RA1LF_0RD1RF_1RA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1362_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LF_1RA0LB_0LD0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
