(* BEC7_1476.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1476) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1476_00 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RE0LD_1LC0LC_1LB1RF_1RA0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_0LE0RD_1RC0RC_1RB1LF_1LA0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1476_01 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA1RD_1LE1RD_0RF0LE_0LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA1LD_1RE1LD_0LF0RE_0RD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1476_02 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RB_0LE0LD_1RF0RB_1RE0RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LB_0RE0RD_1LF0LB_1LE0LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1476_03 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_0LF0LE_0LG1LC_1LB---_1LB0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1476_04 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD1RC_1LE1RD_0LF0LE_1RB1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_0LD1LC_1RE1LD_0RF0RE_1LB1RG_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1476_05 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LD1LB_1LE0LB_1RD---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1476_06 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RC0RD_0RE1RD_1LF1RE_0LB0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_1LC0LD_0LE1LD_1RF1LE_0RB0RF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1476_07 : ~halts (TM_from_str "1RB0RD_0RC---_0RD0RA_1RE0LF_1LF1RD_0RA0LG_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_0LD0LA_1LE0RF_1RF1LD_0LA0RG_1RE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G F [0;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1476_08 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LA_1LE1RA_1LC0RF_1LG0RF_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD0RA_1RE1LA_1RC0LF_1RG0LF_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1476_09 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RG_1RD---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1476_10 : ~halts (TM_from_str "1RB0RD_1LC---_0RE1RD_1LF0RC_1LF1RA_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0LE1LD_1RF0LC_1RF1LA_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1476_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD0LC_1RE0RF_1RF---_1LG0RF_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_0RD0RC_1LE0LF_1LF---_1RG0LF_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1476_12 : ~halts (TM_from_str "1RB0RD_1RC0RC_0LD0RB_0RF1LE_1LG1LF_0LA1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1476_13 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RE_0RB0LE_1RA0LF_1LE0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LE_0LB0RE_1LA0RF_1RE0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1476_14 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LF_1RF---_1LG0LF_1RB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1476_15 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LD1LB_1RE---_1RF1LE_1RG0RF_0LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_1476_16 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RA1LD_0LE1LD_1RA0LF_0RD1LG_1LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1476_17 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LA1LD_0LB---_1LF0RA_1LG0LF_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1476_18 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RG0RF_---1RE_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_---1LE_1RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1476_19 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RC_1RC1RG_1LF1RE_0LA0LF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LC_1LC1LG_1RF1LE_0RA0RF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1476_20 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1LC_1LC0RD_1LC0LF_1LG0LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1476_21 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1LD_1LC0LF_1RC0RA_1RG0LG_1RD1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1476_22 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1LB_0RB0LD_1RG0RF_---1RE_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1RB_0LB0RD_1LG0LF_---1LE_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1476_23 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_1RF0RG_1RC1LE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_1LF0LG_1LC1RE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1476_24 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_0LG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_0RG1LE_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
