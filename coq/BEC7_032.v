(* BEC7_032.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 32) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_032_00 : ~halts (TM_from_str "1RB1LD_1LC---_0LD0LC_1RE0RG_0RF0RA_1LD1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_0RD0RC_1LE0LG_0LF0LA_1RD1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_032_01 : ~halts (TM_from_str "1RB1LD_1LC0LE_0RE0RA_1LE1RG_0LB0RF_1RA---_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RE_0LE0LA_1RE1LG_0RB0LF_1LA---_0LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_032_02 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LE1RD_1RC0RD_1LF0LE_0RG1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RE1LD_1LC0LD_1RF0RE_0LG1RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_032_03 : ~halts (TM_from_str "1RB1LD_1LC1LE_0RB0LD_1LA0LD_0LG1RF_1RE0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D F E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_032_04 : ~halts (TM_from_str "1RB1LE_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LG0LB_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_032_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD0RB_1LA0RE_0LA0LE_0LG0LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_032_06 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD0RG_1LF1LA_1LD---_1LB0RC_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_032_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RD0LA_1LF0LE_1RB0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_032_08 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA0LE_1LG1RB_1LB0LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_032_09 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1RE0LB_0LF1LG_1LA1LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_032_10 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD1LD_1RE---_1LA0RG_0LA0LF_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD1RD_1LE---_1RA0LG_0RA0RF_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G F A [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_032_11 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD1LA_1RE1LD_0RF0RE_0LB1RD_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_032_12 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD0RC_0LE1LF_1LD---_1LF0LA_1LA1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_032_13 : ~halts (TM_from_str "1RB1RA_0RC---_0LD1RC_1RE1RF_1LD0LA_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0RD1LC_1LE1LF_1RD0RA_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_032_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0RD_0LF1LE_1LF1LC_1LG0LD_1RD---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E A (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_032_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LG1LD_0LE0LD_0RF1LF_0RB0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_1RG1RD_0RE0RD_0LF1RF_0LB0LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_032_16 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RD1RC_1LE0RC_0RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LG_1LD1LC_1RE0LC_0LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_032_17 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC1LD_1RE0LA_---1RF_1RD1LA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC1RD_1LE0RA_---1LF_1LD1RA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_032_18 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1RE1RG_1RF---_0RG1RF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1LE1LG_1LF---_0LG1LF_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_032_19 : ~halts (TM_from_str "1RB1RD_0LC0LF_1RD1LC_1RE0RD_1LF1LA_1LC0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_032_20 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_032_21 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_032_22 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1RC_1RE1LG_1LF0RE_0LF1LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1LC_1LE1RG_1RF0LE_0RF1RA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_032_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LC1LB_0LF0RF_1LG1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0RC1RB_0RF0LF_1RG1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_032_24 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RA0LD_1LB1LD_0RB1LC_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
