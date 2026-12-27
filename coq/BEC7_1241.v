(* BEC7_1241.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1241) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1241_00 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LA_0LA0RD_1LF0LG_1LD0LA_---0LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1241_01 : ~halts (TM_from_str "1RB1LE_0RC1LC_1RD1RC_1LA---_1RB1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1LD1LC_1RA---_1LB1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1241_02 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LD1RC_1RG0LE_---1LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1241_03 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RG0LD_0RE0LC_1RF0RB_1RB1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LG0RD_0LE0RC_1LF0LB_1LB1LD_0RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1241_04 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_---0RA_1LA1RD_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1241_05 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_---1LA_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1241_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD1RC_0LE1LG_1LA0LF_1LD0LC_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1241_07 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RD0RD_1RE1LD_0LA0RE_0LB1LD_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1241_08 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_1RE0RD_0LC1RD_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1241_09 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1LG_0LE0RD_0LA1LF_1LG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1241_10 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RE_1RE0LB_0RF0RD_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LE_1LE0RB_0LF0LD_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G A [1] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1241_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LA1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1241_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_0RF1LC_1LA1RG_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1241_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LG_1LE1RA_---0LF_1RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1241_14 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0RC_1RE0RC_1LB1RD_1LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0LC_1LE0LC_1RB1LD_1RA0RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1241_15 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_0LC1LB_1RF1LB_0RG0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_0RC1RB_1LF1RB_0LG0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1241_16 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_1RE1LC_1RA1LA_1LC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1241_17 : ~halts (TM_from_str "1RB1LF_1LC1LC_0LF1LD_1RE1LD_1RC0RE_0LA1LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1241_18 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1LF1RF_0RG0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1RF1LF_0LG0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1241_19 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RE0LD_1LB0LF_0LC0RA_0RG0RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1LE0RD_1RB0RF_0RC0LA_0LG0LE_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1241_20 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD---_1RE0RD_1LA1RG_0LF1LG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LA_1LD---_1LE0LD_1RA1LG_0RF1RG_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1241_21 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD1LC_0LE0RD_0RC1LA_1RC0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1241_22 : ~halts (TM_from_str "1RB1LG_0LC0RE_1RA1LD_1LB1LF_---0RB_1RD0LA_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_1241_23 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LE1LD_1LC---_1LA1LC_1RB0RF_1LD0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat D F F (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1241_24 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1RB_1LE0RE_0LF0LD_0LG---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
