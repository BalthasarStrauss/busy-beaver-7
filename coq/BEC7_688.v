(* BEC7_688.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 688) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_688_00 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RG_---1RF_0RA0LB_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LG_---1LF_0LA0RB_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_688_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LC_1LE0RG_1RA0RF_0RG0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RC_1RE0LG_1LA0LF_0LG0RB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_688_02 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0RC_1RE1RD_1LF1LA_0RA1LG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_0LD0LC_1LE1LD_1RF1RA_0LA1RG_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G F [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_688_03 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1RC_1LE0LD_0RF1RC_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RA_1RD1LC_1RE0RD_0LF1LC_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_688_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LD0RG_1LB1LE_1LB1LF_0LB---_0RA1RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_688_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1LA_1LE1RD_0RF0LE_1LD1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1RA_1RE1LD_0LF0RE_1RD1LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_688_06 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1LA_1LE1RD_0RC0LE_1RA1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1RA_1RE1LD_0LC0RE_1LA1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_688_07 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LE_1LE1RC_1LA0LE_1RA---_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD1RE_1RE1LC_1RA0RE_1LA---_0LF1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_688_08 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD1RF_1LE1RD_0RC0LE_0RE0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD1LF_1RE1LD_0LC0RE_0LE0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_688_09 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RB_0RA0LE_0LD1LE_0RC1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LB_0LA0RE_0RD1RE_0LC1LF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_688_10 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RF_1LE1RD_0RC0LE_1LB0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LF_1RE1LD_0LC0RE_1RB0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_688_11 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0LF_1LE0RE_0RD1LA_1LC1LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_688_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RG_0RE1RG_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LG_0LE1LG_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_688_13 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1RF_1LE---_0RF1RE_1LG0RE_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1LF_1RE---_0LF1LE_1RG0LE_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_688_14 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA0RD_1LD1RE_---1RF_0RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA0LD_1RD1LE_---1LF_0LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_688_15 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA1RD_1RE0RG_1LF---_1LB0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA1LD_1LE0LG_1RF---_1RB0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_688_16 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RD_1RE1RG_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1LD0LD_1LE1LG_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_688_17 : ~halts (TM_from_str "1RB1LA_0LC0LG_---1LD_0RD1LE_1RF0LC_1RA1RF_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_688_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LE_1LA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_688_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RB_1LF0LG_1LA0RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_688_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE0LD_1LC---_0RG1LF_1RG1LB_0LF1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_688_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LA---_0RF0LC_1LF0LG_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_688_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF1LD_0LE0LF_1LA1LC_1RB0LG_1LE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_688_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF1LD_0LE0RD_1LF1LG_0LG---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_688_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1LF0LG_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
