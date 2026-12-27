(* BEC7_1638.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1638) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1638_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RG0LD_0LE1LB_1LF0LD_1RC---_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LG0RD_0RE1RB_1RF0RD_1LC---_1LF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D B [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1638_01 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0LF0RA_1RC1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0RF0LA_1LC1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1638_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RB1RF_0RA0RG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LB1LF_0LA0LG_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1638_03 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1LA1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1RA1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1638_04 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG0LD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG0RD_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1638_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_1RG1RF_1RA0RC_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_1LG1LF_1LA0LC_1RB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1638_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RF0RE_1RG1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LF0LE_1LG1LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1638_07 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD---_1LE0RD_0LE0LB_1LG1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_0LD---_1RE0LD_0RE0RB_1RG1LG_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1638_08 : ~halts (TM_from_str "1RB1RB_0LC0RB_1RA1LD_1LC0LE_1LG0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1638_09 : ~halts (TM_from_str "1RB1RB_1LC---_1RD0LC_0RE1RA_1RE0RF_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC---_1LD0RC_0LE1LA_1LE0LF_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1638_10 : ~halts (TM_from_str "1RB1RB_1LC0RA_0LE0LD_1LE---_0LF1LB_1RG0LC_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1638_11 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RF1LD_0LE---_1LB0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1638_12 : ~halts (TM_from_str "1RB1RB_1RC0RE_0RD1RC_1LE1RA_1LF0RG_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LE_0LD1LC_1RE1LA_1RF0LG_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1638_13 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0LE_1LF1LE_0LC---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1638_14 : ~halts (TM_from_str "1RB1RC_0LA1RG_0LD0LC_1LE1LC_1LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1638_15 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RE1LD_1LC0LD_1RF0RB_1RA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_1LE1RD_1RC0RD_1LF0LB_1LA1LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [1;1;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1638_16 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RF1RD_1LE0RD_0LE0LC_1RB---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_1LF1LD_1RE0LD_0RE0RC_1LB---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1638_17 : ~halts (TM_from_str "1RB1RC_1LA1RA_---1RD_1LE0RG_0LE0LF_1RF1LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LA_---1LD_1RE0LG_0RE0RF_1LF1RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1638_18 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_0RC---_0RA1LF_0LE0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_0LC---_0LA1RF_0RE0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1638_19 : ~halts (TM_from_str "1RB1RC_1LC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1638_20 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RA1RD_---1RE_1LF1RE_1LC0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0LA1LD_---1LE_1RF1LE_1RC0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1638_21 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA1LE_1RA1LF_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1638_22 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LC_0RB0RE_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_1LA1RC_0LB0LE_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1638_23 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RA0LD_1LE1LG_0LC---_0RB1LB_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=00 d1=1 *)
Lemma bec7_1638_24 : ~halts (TM_from_str "1RB1RD_0LC1RD_1RA1LB_0RC0LE_---1LF_1RG0LF_0RG1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.
