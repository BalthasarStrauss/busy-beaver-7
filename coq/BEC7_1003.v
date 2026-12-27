(* BEC7_1003.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1003) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1003_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1LD_0LB---_0RE1RF_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1003_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RC1LD_0LE1LF_0RB1LE_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1003_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LB---_---1LF_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1003_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0LB_1LB0RF_1RG0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0RB_1RB0LF_1LG0RB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1003_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG1LD_1LE0LF_1RC---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1003_05 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE0LB_1LC0LD_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1003_06 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE0LB_1LC0LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1003_07 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1LD_0LE---_1LB0LG_1RA1LF_0RD1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1003_08 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB---_1RA1LE_0RG1RA_0LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1003_09 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB0LG_1RA1LE_1RC0RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1003_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_1LE0LA_0LC1LF_1LE1LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1003_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0RE1LC_0RA1RF_1RE0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_0LE1RC_0LA1LF_1LE0LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1003_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LB_1LE1LD_1RF1RG_---1RA_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1003_13 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LB1LG_1RB1LD_0LE1LA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1003_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1RC_1LG0LE_---1LF_1LC0LD_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1003_15 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD0LC_1LF0LE_---1LC_1RA1LF_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1003_16 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1RF_1LE1RD_0RF0LE_1LD1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD1LF_1RE1LD_0LF0RE_1RD1RB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1003_17 : ~halts (TM_from_str "1RB0RA_1RC1RC_0LD0RA_1LG0LE_0RC1LF_0LG---_1RC1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1003_18 : ~halts (TM_from_str "1RB0RB_0LC0RB_1RA1LD_0LE1LD_1RA0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=010 *)
Lemma bec7_1003_19 : ~halts (TM_from_str "1RB0RB_0LC0RC_1RE1LD_0RA0LG_1RF1LA_1RA---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LC_1LE1RD_0LA0RG_1LF1RA_1LA---_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G [1;1] [0;0] [0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1003_20 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RB0LD_0LE0LG_0LF1LG_1RC---_1RD1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1003_21 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RE0LD_0LC0RF_1LF1LG_0RG1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1LE0RD_0RC0LF_1RF1RG_0LG1RB_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1003_22 : ~halts (TM_from_str "1RB0RB_1LC0RG_0RD1RD_1LE1RC_1LF1RA_0RD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_0LD1LD_1RE1LC_1RF1LA_0LD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1003_23 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LD_1RE0LC_1RG0RF_---0LA_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RD_1LE0RC_1LG0LF_---0RA_1RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1003_24 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RD0LC_0RD1LE_0RA1LF_0LA0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
