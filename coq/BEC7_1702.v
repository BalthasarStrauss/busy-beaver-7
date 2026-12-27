(* BEC7_1702.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1702) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1702_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RD1LD_0LE1LF_0RB1LE_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1702_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1LD_0LB---_1RF---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1702_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RC1LD_0LB1LE_1RF---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1702_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD1LD_0LE0LF_0RB1LE_---1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1702_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF0LD_1LE0LF_0LB---_1RA0RG_0RE1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1702_05 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE0LB_1LC0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1702_06 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_1RC0LE_1LC0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1702_07 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LD0LC_0LE0RA_1RF0RG_1RE---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LB_0RD0RC_0RE0LA_1LF0LG_1LE---_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1702_08 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LD1LD_1LE0LE_1RF0RC_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_1702_09 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD1RA_1LE0RC_0LG1LB_---0LE_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RF_1LD1LA_1RE0LC_0RG1RB_---0RE_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A E E (@nil Sym) (@nil Sym) [0;0;1;1] [0;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1702_10 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LD0RG_0LD0LE_1LF1LE_1RG0RB_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A B [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1702_11 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LG1LE_---1LF_1LC0LC_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1702_12 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LE_1LF0LE_1LD1LC_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=10 *)
Lemma bec7_1702_13 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_0RF1LE_1LD0LE_1LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_0LF1RE_1RD0RE_1RA0LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1702_14 : ~halts (TM_from_str "1RB0RB_0LB1LC_1LD1RG_1LE0LD_0RF1LF_---1RA_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RB1RC_1RD1LG_1RE0RD_0LF1RF_---1LA_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1702_15 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LF1LD_1LE---_0LB1LG_1RB0RE_1LC0LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1702_16 : ~halts (TM_from_str "1RB0RB_0LC0RB_0RD1LD_0LE1LD_1RA0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1702_17 : ~halts (TM_from_str "1RB0RB_0LC1LE_1RE1LD_1RB0LD_1RA1RF_0RG0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RE_1LE1RD_1LB0RD_1LA1LF_0LG0LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1702_18 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LD_1RE0LC_0RG1RF_---1RD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RD_1LE0RC_0LG1LF_---1LD_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1702_19 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_1RG1RF_1RD0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_1LG1LF_1LD0LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1702_20 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LC_---0RF_1RG0RA_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RC_---0LF_1LG0LA_0LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1702_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LG_0RF1RD_0LC0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RG_0LF1LD_0RC0LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1702_22 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LF_0LE1LD_1RA0RF_0LC1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1702_23 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0RC_0LD0LE_1RF1LE_1RG1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LG1LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1702_24 : ~halts (TM_from_str "1RB0RC_0LA1RE_1LD0LF_1LA1LD_1LD0RE_1LG0LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.
