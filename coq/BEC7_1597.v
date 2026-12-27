(* BEC7_1597.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1597) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1597_00 : ~halts (TM_from_str "1RB1RF_1LC---_1RA0RD_1LE1RD_1LC0LE_0RG1LC_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LA0LD_1RE1LD_1RC0RE_0LG1RC_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1597_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_---1LD_1LE0LD_0RF0LC_0RB1RA_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_---1RD_1RE0RD_0LF0RC_0LB1LA_0LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1597_02 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0LC_1RE0RF_0RB0RD_0RA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0RC_1LE0LF_0LB0LD_0LA0RG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1597_03 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1RD1LE_1LC0RA_0RA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1LD1RE_1RC0LA_0LA1LG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1597_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_1RG0RF_1RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_1LG0LF_1LB0LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1597_05 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LD0LC_1RE0RF_0RB0RD_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1RD0RC_1LE0LF_0LB0LD_0LA0RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_1597_06 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RD_1LF1LE_0RE1LC_1RG0LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD0LD_1RF1RE_0LE1RC_1LG0RE_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1597_07 : ~halts (TM_from_str "1RB1RF_1RC1LA_1RD0RB_1LE---_0RF1RE_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RA_1LD0LB_1RE---_0LF1LE_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1597_08 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD1LA_1RA1LE_1RC0LE_0RG0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD1RA_1LA1RE_1LC0RE_0LG0LD_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1597_09 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0LA_1LE0LD_1RA0RF_0RE0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0RA_1RE0RD_1LA0LF_0LE0RG_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [0;1;0;0] [0;0;1;0] [1;0;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1597_10 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0RF_1LE1RD_0LE1LA_0RG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD0LF_1RE1LD_0RE1RA_0LG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1597_11 : ~halts (TM_from_str "1RB1RG_0LC0RG_0RF1LD_0LE0LD_0LC1RC_0RG---_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LG_0LF1RD_0RE0RD_0RC1LC_0LG---_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1597_12 : ~halts (TM_from_str "1RB1RG_0LC1RA_---1RD_1LE0RD_0LE1LF_1RF1LB_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LA_---1LD_1RE0LD_0RE1RF_1LF1RB_0LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0110 *)
Lemma bec7_1597_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD---_0LE0LB_1RA1RF_1LG1LD_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD---_0RE0RB_1LA1LF_1RG1RD_1LA0RF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A F (@nil Sym) (@nil Sym) [0;1;1;1] [0;1;1;0] [1;1;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1597_14 : ~halts (TM_from_str "1RB1RG_0RC1RE_0RD0LC_1LE1RF_1LC1RE_---0RG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_0LD0RC_1RE1LF_1RC1LE_---0LG_1RB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1597_15 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_1RA0LA_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_1LA0RA_0LC0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1597_16 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1LB_0LF1RD_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RC1RB_0RF1LD_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1597_17 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LF1LD_0LE---_1RA1LF_1LE0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1597_18 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1LE1LC_1RF0RA_0RC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1RE1RC_1LF0LA_0LC0LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1597_19 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1LC_1RF1RC_0LE0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1RC_1LF1LC_0RE0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1597_20 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1LE0LD_0RF0RB_0RG1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1RE0RD_0LF0LB_0LG1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1597_21 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF0RD_1LE1RD_0LC0LE_0RB1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF0LD_1RE1LD_0RC0RE_0LB1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1597_22 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LE1LA_---1RE_0RB0LF_0LE0RG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LD_1RE1RA_---1LE_0LB0RF_0RE0LG_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1597_23 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_1RF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1597_24 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LG1LD_1LE1LC_1RB---_0LC0RF_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
