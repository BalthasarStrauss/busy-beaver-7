(* BEC7_343.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 343) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_343_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE1LC_1LF1RE_1LG0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE1RC_1RF1LE_1RG0RA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_343_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1LE0RG_0LF---_1LC0LF_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_343_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE1LD_1LC---_1RB1LF_1LG0LF_1LE1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_343_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LE1LF_1RA1LC_0LC1LG_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_343_04 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB0LG_1LE1LC_1LF---_1RA1LE_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_343_05 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LC1LD_1LF1LE_0LB0RG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_343_06 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD1RE_1LC---_1RA1LF_1LE0LG_0LE0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_343_07 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_1LF0LE_0LG1LC_0RG---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_343_08 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LC0LD_1RF1LE_0LF0LD_0LG---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_343_09 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE---_1LF0LG_1RA1LE_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_343_10 : ~halts (TM_from_str "1RB0RB_0LC0RC_1RE1LD_1RB0LD_1RA1LF_0RG1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LC_1LE1RD_1LB0RD_1LA1RF_0LG1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_343_11 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LD1LC_1RE1LF_1RA1LF_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_343_12 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LF_0LE1LD_1RA0LD_---1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_343_13 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LG_---1RE_1RA0LF_0LE1LF_1RA1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_343_14 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0RG_0RF1LE_0LE0LC_0LG1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0LG_0LF1RE_0RE0RC_0RG1LB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_343_15 : ~halts (TM_from_str "1RB0RB_1RC0RB_1LD0LE_1LF1LE_0LC0RA_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_343_16 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD0RD_1LE0LA_1RA1LF_1RD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LG_1LD0LD_1RE0RA_1LA1RF_1LD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_343_17 : ~halts (TM_from_str "1RB0RB_1RC1RB_0RD1RG_1LE0RD_0LE0LF_1RA1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_0LD1LG_1RE0LD_0RE0RF_1LA1RF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_343_18 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD1LA_1LE1RD_0RC0LE_---1RG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD1RA_1RE1LD_0LC0RE_---1LG_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_343_19 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1LF_0LG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1RF_0RG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_343_20 : ~halts (TM_from_str "1RB0RC_1LC---_0RG0RD_1LE1RD_1LF0LE_0RF0LB_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LG0LD_1RE1LD_1RF0RE_0LF0RB_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_343_21 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1RC1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1LC1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_343_22 : ~halts (TM_from_str "1RB0RC_1LC---_1RE1LD_1RA0LA_0RF1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LE1RD_1LA0RA_0LF1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_343_23 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0RA_1RB0LE_0LG1LC_1LB0RD_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_343_24 : ~halts (TM_from_str "1RB0RD_0LB0RC_1RD1LF_1RE0LF_1LB0RE_1LG---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0LC_1LD1RF_1LE0RF_1RB0LE_1RG---_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B [0;0] [0;0] [1] [0] 5000%N. Qed.
