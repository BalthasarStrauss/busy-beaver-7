(* BEC7_1507.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1507) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1507_00 : ~halts (TM_from_str "1RB1LG_0LC1RE_1RB1LD_1LC0LF_0RG0RA_0RB0LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_1507_01 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LD1LC_1LE---_1LA1LC_1RB0RF_1LC0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat C F F (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1507_02 : ~halts (TM_from_str "1RB1LG_0RC0LE_1LD0RB_1LD1LA_1RF1LE_0LA0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1507_03 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE1LF_---0LF_1RC1LD_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1507_04 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA1RD_0RE---_1RF0RD_1RC1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA1LD_0LE---_1LF0LD_1LC1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F G A [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1507_05 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LC0LD_1RE1RB_1RF1LA_---0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RC0RD_1LE1LB_1LF1RA_---0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1507_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1507_07 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_1LB0LD_---0RF_1RB1RG_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_1RB0RD_---0LF_1LB1LG_1LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1507_08 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LA0LD_0LE1LD_1RF1LE_0RB0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1507_09 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RD1LC_1RE0RD_0LB0RE_0LG---_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_1507_10 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0RC_0LE1LF_0LF0LA_1RA1LE_1LC0LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G C (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1507_11 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LC1LD_0LG1RB_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1507_12 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LE1RD_0LA1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1507_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LF_1LE0RC_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1507_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RA_---1LE_0LF0LF_1LG0LD_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1507_15 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LC1LD_0LD1RE_1RF1RB_---0RG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1507_16 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RF_1LE1LD_1LB---_1RC1RA_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1507_17 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0RD_1LE1RC_1LA0LE_1RE0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0LD_1RE1LC_1RA0RE_1LE0LC_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1507_18 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_1RB1LE_0LA0LF_1LA1RE_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1507_19 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LE_1RF1RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RE_1LF1LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1507_20 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RB_0LD1RE_1LF0RB_1LG1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LB_0RD1LE_1RF0LB_1RG1RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1507_21 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RD1LB_1RG1RE_0RF0RD_1RC0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_0LD1RB_1LG1LE_0LF0LD_1LC0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1507_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB0RF_1LG0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB0LF_1RG0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1507_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_0RG1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_0LG1RA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1507_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RG1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LG1LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
