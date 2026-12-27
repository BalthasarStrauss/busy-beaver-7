(* BEC7_1754.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1754) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1754_00 : ~halts (TM_from_str "1RB0LD_0LC1RF_0RG1LD_1LE0LA_1RB0LG_0RF0RE_---1RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1754_01 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RC_1RA1RE_1RF1LA_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LC_1LA1LE_1LF1RA_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1754_02 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LB_1LE---_1LF0LD_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1754_03 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0RD_0LB1LE_1LA0RG_0LA1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---0LD_0RB1RE_1RA0LG_0RA1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1754_04 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_1RF1LE_1LA---_1LB0LF_0RC1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1754_05 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_---1RE_1LF1LG_1LA0LG_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1754_06 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1LF_0LE1LC_1LB0RA_---1RG_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1754_07 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RG_---1LE_1LF0LE_0RB1LA_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1LG_---1RE_1RF0RE_0LB1RA_0LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1754_08 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RC_0LF1LE_1RF0LG_1LA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1754_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_1LF1LC_0LF1RA_---1RG_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_1RF1RC_0RF1LA_---1LG_1LC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1754_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LA1LC_1RG0LF_1RC1RB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RA1RC_1LG0RF_1LC1LB_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1754_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RF1RE_---1RB_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LF1LE_---1LB_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1754_12 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0LC_1RF1LE_0LF0LB_0LB---_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1754_13 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_1LF0LF_1RA0RG_1RB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1754_14 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LC0LD_1RE0LF_1RB0LG_---1LD_1RE1LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1754_15 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RC_0LA0LF_1RF---_0LG1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1754_16 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RC_0LD0LE_1RF1LA_1RG---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LC_0RD0RE_1LF1RA_1LG---_0RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1754_17 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA1LE_1LG1LF_1LC0LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=0 d1=001 *)
Lemma bec7_1754_18 : ~halts (TM_from_str "1RB0LE_1LC1RE_---0LD_0LE0LF_1RA0RE_1LG0LF_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_---0RD_0RE0RF_1LA0LE_1RG0RF_1RA1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E F G [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1754_19 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LD_1LA0RG_0LA0LF_1RF1RC_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0RD_1RA0LG_0RA0RF_1LF1LC_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1754_20 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RC_1LE0RE_0LB0RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LC_1RE0LE_0RB0LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1754_21 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD1RG_1LE1RA_1RB0LF_0RB1LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD1LG_1RE1LA_1LB0RF_0LB1RD_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1754_22 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE0RD_1LF1LA_0LA1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1754_23 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RD1LA_1RE1LD_0LC0RE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1754_24 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD1LB_1RE0RD_1LA1RD_1LG0LB_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
