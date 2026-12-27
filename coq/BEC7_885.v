(* BEC7_885.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 885) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_885_00 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_0LF0RG_1RF1RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_0RF0LG_1LF1LA_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_885_01 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF1RG_0LG1RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF1LG_0RG1LF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_885_02 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LF_1RE1RA_0LG0LF_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RF_1LE1LA_0RG0RF_1LG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_885_03 : ~halts (TM_from_str "1RB---_1LC0RE_0RD1RC_1LE0RG_1LF0RG_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LD1LC_1RE0LG_1RF0LG_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_885_04 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LC_0RE0RD_1LF0LC_0LG1LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_885_05 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_0RF1RG_1LD1RF_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_0LF1LG_1RD1LF_1LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_885_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0RE1RF_1RD0RF_0RG0RB_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0LE1LF_1LD0LF_0LG0LB_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_885_07 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0RG0RF_1RA0RG_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0LG0LF_1LA0LG_1LF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_885_08 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LE1RE_1LC0RF_1RB0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RE1LE_1RC0LF_1LB0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_885_09 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RF_1RA1RD_1RG0LB_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LF_1LA1LD_1LG0RB_0LE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_885_10 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_1RG1RF_0RC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_1LG1LF_0LC0LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_885_11 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LG_0RF1RF_0RC0RA_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RG_0LF1LF_0LC0LA_1LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_885_12 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE0RG_1RF1LE_0RG0RD_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE0LG_1LF1RE_0LG0LD_1LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_885_13 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE1RG_1RA0LF_0RB1LE_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE1LG_1LA0RF_0LB1RE_0LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_885_14 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_0RA0RF_1LC0RG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_0LA0LF_1RC0LG_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_885_15 : ~halts (TM_from_str "1RB---_1LC1RG_0RG1RD_1LE1RD_1LF0LE_0RF1RC_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LG1LD_1RE1LD_1RF0RE_0LF1LC_0LB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_885_16 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1RE1LB_1LB1LE_1LA1LD_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_885_17 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1LE0LD_0LF0RF_0RG0LB_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_1RE0RD_0RF0LF_0LG0RB_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_885_18 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1RF1LE_0LC1LA_1RB1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_885_19 : ~halts (TM_from_str "1RB---_1RC0RB_1RD1RB_0RE1RD_1LF0RD_0LG0LA_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1LD1LB_0LE1LD_1RF0LD_0RG0RA_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_885_20 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0RE0LD_1LC1RE_0RG0RG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0LE0RD_1RC1LE_0LG0LG_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_885_21 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LE0LE_0RC0LF_1RE0LE_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1RE0RE_0LC0RF_1LE0RE_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_885_22 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LG0LF_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_885_23 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LB_0LF1LA_1RG1LF_1RF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_885_24 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LG_0LF1LF_1RD1LF_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.
