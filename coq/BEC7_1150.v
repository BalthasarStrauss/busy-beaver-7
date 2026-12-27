(* BEC7_1150.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1150) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1150_00 : ~halts (TM_from_str "1RB0LC_1LA1RC_1LD0RC_0LE1LD_0RB1LF_---1LG_1LD0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1150_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_0RD0LC_1LE---_1LA0RA_1RB0RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_0LD0RC_1RE---_1RA0LA_1LB0LG_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1150_02 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD0LC_0RE1LB_1RF1RD_1LC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD0RC_0LE1RB_1LF1LD_1RC1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1150_03 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG0LD_0RE0RD_1LF---_0RB1RD_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG0RD_0LE0LD_1RF---_0LB1LD_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1150_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1150_05 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LA1LD_1LA0RE_1RD1RF_1RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RD_0RA1RD_1RA0LE_1LD1LF_1LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1150_06 : ~halts (TM_from_str "1RB0LC_1RC1LE_1RD0LD_1LE0RD_0LF1LE_1RC1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1150_07 : ~halts (TM_from_str "1RB0LD_0LC1RF_0RG1LD_1LE0LA_1RB0LG_0RF0RA_---1RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1150_08 : ~halts (TM_from_str "1RB0LD_0RC0RE_0LD0RC_1LA0LG_1LF---_1RC1LF_1RE1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1150_09 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LC0LA_1RB1LD_1RG0LF_0LE---_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1150_10 : ~halts (TM_from_str "1RB0LD_1LC---_1RD0RC_1LE1RC_0RF0LE_1RG0RB_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LD0LC_1RE1LC_0LF0RE_1LG0LB_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1150_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RE1LD_1LA1LF_0RB1RA_0RC0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1150_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LC_1LA0LG_0RB1LF_1RF1RA_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1150_13 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1RC_1LA0LD_1RF0LE_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1LC_1RA0RD_1LF0RE_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1150_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1RC_1LA0LD_1RF1RE_1RB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1LC_1RA0RD_1LF1LE_1LB0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1150_15 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0RD_1LA1LD_0RB1RE_---1LG_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1150_16 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_0LB1RE_1RF0RG_1LE0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_0RB1LE_1LF0LG_1RE0LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B C C [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1150_17 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_---1LE_1LA0RG_1LB1LF_0RE0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [1] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1150_18 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_0LF1RA_1RC1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_0RF1LA_1LC1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1150_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_1LF1LC_1RC1RA_---0RG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_1RF1RC_1LC1LA_---0LG_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1150_20 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_0LE1RF_1RG---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_0RE1LF_1LG---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1150_21 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RA1LD_1LC1LB_1LA0LF_1LA---_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1150_22 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RA1LD_1LC1LB_1LA1RF_0LA---_0RB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1150_23 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LC0RB_0LA---_0RF1LE_1RC0LG_1LF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1150_24 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LA0RE_1RB0LA_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RA0LE_1LB0RA_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A E [1] [0] [1;1] [1;1] 5000%N. Qed.
