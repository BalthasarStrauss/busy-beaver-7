(* BEC7_190.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 190) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_190_00 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LD1LB_0LE0LD_0LF0RB_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_190_01 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1RD_1LE1LF_0RB0RF_1LD0LG_1LF0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_190_02 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_---0LF_0RG0LG_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_190_03 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LA1RF_1LE0RE_1LF0LG_1RA1LD_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_190_04 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LE_0LC0LG_1LA---_0RB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_190_05 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LE_0RC0LD_1LF---_1LG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_190_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LF0LD_1LE0RC_1LC0LG_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_190_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1LG---_0RG0RE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_190_08 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LC1LG_1LF---_1RA1LF_0RB1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_190_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RD_0RB1LE_1RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_190_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LE0RB_1LF1LE_1RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_190_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LG0LD_1LE---_0RF0LF_0LB1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_190_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE0LB_1LC1LG_1RA1LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_190_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1LE1LB_1RA0LB_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_0RF0RD_1RE1RB_1LA0RB_0RA1RG_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_190_14 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD1LD_1LE0LE_1RF0RC_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_190_15 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_0RE1LE_0LC---_1RA1LC_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_190_16 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1RC_0RE0LD_1LC1LA_1RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD1LC_0LE0RD_1RC1RA_1LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_190_17 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0RF1LE_1LD0LE_1LG0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_0LF1RE_1RD0RE_1RG0LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_190_18 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LE_0LC0RA_1LC0LF_1RD0LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_190_19 : ~halts (TM_from_str "1RB0RB_0LC1RA_1RD1LC_1LE0RD_0RA1LF_0LA0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_190_20 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RE0LD_0LC---_1LF1RE_1LB0LG_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LE0RD_0RC---_1RF1LE_1RB0RG_0LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_190_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_0RG1RF_1RD0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_0LG1LF_1LD0LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_190_22 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LG_0RF1LE_0LE0LC_---1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0RG_0LF1RE_0RE0RC_---1LB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_190_23 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_1LE0RD_0LE0LF_1RA1LF_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LG_0LD---_1RE0LD_0RE0RF_1LA1RF_0RF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_190_24 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RE1RF_0LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LE1LF_0RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.
