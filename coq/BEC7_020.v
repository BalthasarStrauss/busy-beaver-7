(* BEC7_020.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 20) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_020_00 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LE0RD_0RD0RB_1LF0LA_0LG---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_020_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_---1LE_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_020_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LG_---1LE_0LF1RB_1LA0LG_1LF1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_020_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RD_0LD1LE_0LF1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_020_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RE_0LF1LE_0LD1RA_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_020_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RF_0LG1LE_0LD1RC_0LA---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_020_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0RE_0RD0LF_1LG---_0LC1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_020_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LA1LE_0LF0LF_1LC0LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_020_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LF1LE_0LC0RD_1RG---_0LE1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_020_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD1RG_0RE1RD_1LF1RE_0LA0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD1LG_0LE1LD_1RF1LE_0RA0RF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_020_10 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RC_0LD0LA_0RF0RG_---1RC_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LC_0RD0RA_0LF0LG_---1LC_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_020_11 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1RC_1RE---_1LF1RE_0LA0LF_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD1LC_1LE---_1RF1LE_0RA0RF_0LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_020_12 : ~halts (TM_from_str "1RB1LB_1RC0RF_0LC1RD_0RE---_1LA1RE_1LG1RF_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LF_0RC1LD_0LE---_1RA1LE_1RG1LF_1RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_020_13 : ~halts (TM_from_str "1RB1LC_1LA0LE_0LD1LG_0RB1LD_1RF1LE_1RB0RF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_020_14 : ~halts (TM_from_str "1RB1LC_1LC---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_020_15 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_---0RF_1RG1RD_0LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_020_16 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RF0RD_0LB1RE_0LA0RE_1RE1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_020_17 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LD0LC_1LE0RE_1RF1RB_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_1RD0RC_1RE0LE_1LF1LB_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_020_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1LA0LF_---1RG_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_020_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1LF0LG_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_020_20 : ~halts (TM_from_str "1RB1LE_0LC---_1LF1RD_0LA1RG_0LC0LB_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_020_21 : ~halts (TM_from_str "1RB1LE_0RC0LC_1RD0LG_1LE0RD_0LB1LF_1RF1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_020_22 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD0RF_0LA---_1LD0LF_0LG1LF_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_020_23 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD1RC_1LA1LB_1RC0LE_---0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD1LC_1RA1RB_1LC0RE_---0LG_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_020_24 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB0RG_---1LE_1LF0LE_1LG0LD_0LA0RG") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E G (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.
