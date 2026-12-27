(* BEC7_108.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 108) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_108_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1RG0RC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1LG0LC_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_108_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RF0RE_1RG0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LF0LE_1LG0RA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_108_02 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LD1LC_0LE1LD_1RF1LE_0RA0RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_108_03 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD0RA_1RG0LE_---0LF_0LD1LC_1RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RA_1RD0LA_1LG0RE_---0RF_0RD1RC_1LG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_108_04 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RC_1LE0RC_1RB0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD1LC_1RE0LC_1LB0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_108_05 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0RA_1LE1RD_0LF0LE_1LB1LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LG_1LD0LA_1RE1LD_0RF0RE_1RB1RD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_108_06 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1RE0LG_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LC_0LD---_1LE0RG_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_108_07 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RE_0LE1LF_1RA0LD_1LE0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0RD1LE_0RE1RF_1LA0RD_1RE0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_108_08 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RE0LD_0LC1LB_0RF1RA_1LC---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LE0RD_0RC1RB_0LF1LA_1RC---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=111 *)
Lemma bec7_108_09 : ~halts (TM_from_str "1RB1RC_1LC1RC_1RF1LD_1LE0RG_0LC0LE_1RE---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LC_1LF1RD_1RE0LG_0RC0RE_1LE---_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G E E (@nil Sym) (@nil Sym) [1;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_108_10 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LB_1RE0RG_0RF---_1LB0RF_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RB_1LE0LG_0LF---_1RB0LF_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_108_11 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LG_1RE0RE_0RF1RE_1LB0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RG_1LE0LE_0LF1LE_1RB0LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_108_12 : ~halts (TM_from_str "1RB1RD_0LC0RB_1RG1LD_1RA0LE_1LG0LF_---1LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_108_13 : ~halts (TM_from_str "1RB1RD_0LC1RG_0RD1RD_1LE0RA_1LF1RE_0RB0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LG_0LD1LD_1RE0LA_1RF1LE_0LB0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_108_14 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RE0RE_---0RF_1RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LE0LE_---0LF_1LG0LF_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_108_15 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1RD_0RF0LE_1LB1RE_1RE0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1LD_0LF0RE_1RB1LE_1LE0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_108_16 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_1RE0RA_---1RF_1LB0RB_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RG_1LA0RB_1LE0LA_---1LF_1RB0LB_1LF1RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1] [1;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_108_17 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD0LC_0RE1LC_1RF---_0RG0RF_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD0RC_0LE1RC_1LF---_0LG0LF_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_108_18 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LG1RA_1LE---_1LF0RE_0LF0LG_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RG1LA_1RE---_1RF0LE_0RF0RG_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_108_19 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA0RE_0RF0LB_1RG0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA0LE_0LF0RB_1LG0LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_108_20 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RF_1LE0RD_0LE0LA_1LA1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA0LF_1RE0LD_0RE0RA_1RA1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_108_21 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0RC_0RB1LE_0LA1RA_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_108_22 : ~halts (TM_from_str "1RB1RD_1RC1LG_1RD0RC_0LE1LF_0LG1LA_0LA1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_108_23 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RC_1RE1LA_1LF0RE_0LF0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LC_1LE1RA_1RF0LE_0RF0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_108_24 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0LD_0RA1LF_1LF1RE_0LD0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD0RD_0LA1RF_1RF1LE_0RD0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
