(* BEC7_559.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 559) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_559_00 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RA0LD_1LB1LF_0RB1LB_1LA1RG_0LA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_559_01 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF1LD_1RC1LE_1LC---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_559_02 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_1LE1LA_0LF---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_559_03 : ~halts (TM_from_str "1RB0LF_0LC1RE_---0LD_1LA1LD_1LA0RE_1RB1LG_1RD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_559_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1LD_0LE0RD_0RB0LG_1RD1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_559_05 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0LB_0RE0RD_1RC0RG_0LA1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0RB_0LE0LD_1LC0LG_0RA1LC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_559_06 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD1LB_1RE0RD_1LA1RG_1LD0LB_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_559_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA1LD_1RE1LG_0RB1RE_1LA1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_559_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_---1RD_0LE1LD_1LF1LG_1LA0RD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G A [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_559_09 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RD0LC_1RE0RG_1LA0RD_1RB---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0LD0RC_1LE0LG_1RA0LD_1LB---_1RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_559_10 : ~halts (TM_from_str "1RB0LF_1RC---_0RD---_1RE0RC_1LF1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD---_1LE0LC_1RF1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_559_11 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RE_1LE0RD_0LA0RA_1LG0RA_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LE_1RE0LD_0RA0LA_1RG0LA_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C G G [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_559_12 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LA_1RE1LD_0LC0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_559_13 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD0RD_0RE0RF_1LF1RD_0LA0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD0LD_0LE0LF_1RF1LD_0RA0RG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_559_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RB_1LE0RD_0LE0LA_1RA1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LB_1RE0LD_0RE0RA_1LA1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_559_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1RA0LA_1LG1LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_559_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0RF_1LA1LD_0LA0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1000 *)
Lemma bec7_559_17 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD0RB_1LA1LD_0LC1RB_1LC0LG_---0LD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;1;0] [1;0;0;0] [1;0;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_559_18 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG1RD_0RE---_1LA1LC_0RB1RA_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_559_19 : ~halts (TM_from_str "1RB0LG_0LC1LB_0RD1LD_1LE1LA_1RE1RF_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_559_20 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RG1LD_0LE1LA_1LF---_1LB0RF_1RF0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_559_21 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD1LC_1RB1LF_0LF0RE_0RD0LA_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_559_22 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD1LC_1RB1LF_1RB0RE_---0LA_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_559_23 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LE1LD_1LC0LA_0RB0RD_1RB0RF_---1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_559_24 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD---_1RE0RD_0LF1LE_1RC0LA_0RA1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
