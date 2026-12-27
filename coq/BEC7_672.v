(* BEC7_672.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 672) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_672_00 : ~halts (TM_from_str "1RB1LC_0LC1RD_---1LA_1RE0RE_0RF1RE_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_---1RA_1LE0LE_0LF1LE_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_672_01 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1RG_1LE---_1RA0LF_1LA1LD_0LE1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_672_02 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_1LF1RB_1LG0LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C D B [0;1] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_672_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LG_0LE---_1RF0LE_0RF1RB_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_672_04 : ~halts (TM_from_str "1RB1LC_1RC0LE_0LD0RF_---1LE_1LB1LE_0RC1RG_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_672_05 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RA0LB_1RE1LD_0LF0RE_0RD0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_672_06 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LD0LC_0RE1LB_1RG0RF_1LE0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RD0RC_0LE1RB_1LG0LF_1RE0RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=10 *)
Lemma bec7_672_07 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA1RG_0LF0LE_0LD---_0RB1LA_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA1LG_0RF0RE_0RD---_0LB1RA_0LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D F [0] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_672_08 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1RB_0RF0LE_1LA0LE_0RA1RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1LB_0LF0RE_1RA0RE_0LA1LG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_672_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD0RA_1LA0LE_1LG1LF_0LG---_1RF0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_672_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_0RF0LG_0LB1RC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_672_11 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LC_---1LE_1LA0RF_1LC1RG_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RC_---1RE_1RA0LF_1RC1LG_1LF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_672_12 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LC1LA_1RE1RC_---0RF_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LD_0RC1RA_1LE1LC_---0LF_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_672_13 : ~halts (TM_from_str "1RB1LE_0LC0RD_0LF1LA_1LE0RB_1LA0LC_1RE1LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_672_14 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LE0LF_0LG0RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_672_15 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LB_1LE0RD_0LA0LF_1LG0LF_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_672_16 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1LC_0LA0RD_1LF---_1RC0LG_0LB1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_672_17 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1LF_0LA0RG_1LB---_1LC0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_672_18 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_0LA---_1RB0LE_1RG1LC_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_0RA---_1LB0RE_1LG1RC_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_672_19 : ~halts (TM_from_str "1RB1LE_0RC1RA_0LD1LG_1LA1LB_1RF0LE_0RF0LC_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_672_20 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RA1LD_0LB0RF_---0LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_672_21 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RC_0RD0LA_1RF1LB_1LD1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_672_22 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1RF_1LE0RD_0LE1LB_1RC---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1LF_1RE0LD_0RE1RB_1LC---_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_672_23 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD0LA_1LB0RC_0LB1LF_0RB0LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1010 *)
Lemma bec7_672_24 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0LF_1LA1LD_0LC0RC_1LG0RA_---1LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G B (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;0;1] [1] 5000%N. Qed.
