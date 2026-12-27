(* BEC7_800.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 800) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_800_00 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD1LC_1LE0RG_1RG0LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_800_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1RD_0LB1LD_1LF---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_800_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1RD_1LB1LE_---0LD_1RA1LF_0LB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_800_03 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF1LD_0LE1RB_1LB0LE_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_800_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE0LB_1LC0LE_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_800_05 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LE0LD_0LC1LF_1RA1LE_1LG---_1LB1RC") c0.
Proof. solve_bec7_vm 1000%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_800_06 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LD1LD_0LE0LG_1LF0LA_1RA1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_800_07 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RD1LC_1LF1LE_1RB0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_800_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RF1LD_0LE0LF_0LF---_0RB0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=011 *)
Lemma bec7_800_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_1LE---_0LC0RB_1RE0LB_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RF0RD_1RE---_0RC0LB_1LE0RB_1RA1RA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat A D (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_800_10 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RF_0RF1LE_0LC0LF_0LE0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_800_11 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LD0RA_1LB0LE_0LD1LF_0LG---_1RC1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_800_12 : ~halts (TM_from_str "1RB0RB_1LC0LB_1RE1LD_1LB---_1RF0RE_1LB0RG_0RA1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_800_13 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA1RE_0LE0LF_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_800_14 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RB_---1LE_0LE0LF_0LG1RE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LB_---1RE_0RE0RF_0RG1LE_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E G [1;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_800_15 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0RC_0LD0LE_1RE1RF_0LG---_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD0LC_0RD0RE_1LE1LF_0RG---_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_800_16 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RA_1RE1RC_0LF1RF_0RC1LG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0LA_1LE1LC_0RF1LF_0LC1RG_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_800_17 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_800_18 : ~halts (TM_from_str "1RB0RC_1LC---_0RA1RD_1RA1RE_1LF1RA_1LG1LF_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LA1LD_1LA1LE_1RF1LA_1RG1RF_1LE0RF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D F (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_800_19 : ~halts (TM_from_str "1RB0RC_1LC1LG_0RF1RD_1LE0RD_0LE0LB_1RA1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_0LF1LD_1RE0LD_0RE0RB_1LA1LC_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_800_20 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RD0LC_0LB1RE_0RF---_1RG1LG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LD0RC_0RB1LE_0LF---_1LG1RG_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_800_21 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_0RC1LC_1LB0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_800_22 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_1RF0LE_0LG1LC_---1LG_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_800_23 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD0RE_1LE0RD_0LE0LF_1RB1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_1LD0LE_1RE0LD_0RE0RF_1LB1RG_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_800_24 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD0RG_1LE0RD_0LE0LF_1RB1LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_1LD0LG_1RE0LD_0RE0RF_1LB1RF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
