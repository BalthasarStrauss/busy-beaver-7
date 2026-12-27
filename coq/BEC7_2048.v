(* BEC7_2048.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2048) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_2048_00 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0LA_1LB0RC_---1RB_0LB1LG_0RB0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2048_01 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1RF_1LB1LD_0RF0LD_0LG0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2048_02 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD---_1RE1RD_1LA0LE_0RG0RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD---_1LE1LD_1RA0RE_0LG0LA_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2048_03 : ~halts (TM_from_str "1RB1LF_0LC---_1RD1LC_1RE0RD_1LA0LC_0LG1LG_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2048_04 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_1LB1LE_0LF1LG_1LA0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2048_05 : ~halts (TM_from_str "1RB1LF_0LC0RC_0LA1RD_1RE---_0RB0RE_0LG1LF_0RC0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_2048_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RE1LD_0LC0LG_1RA0RE_1LE0LD_1LF---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F E (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2048_07 : ~halts (TM_from_str "1RB1LF_0LC1LF_1LE0LD_1LB1LG_1RF1LE_1RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2048_08 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RA1LD_1LA1LC_0LC0RE_1LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2048_09 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1LA_1LE1LD_1RF0LD_1LC0RG_0RF1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2048_10 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RC_1LE0RC_1RG0LF_0LE1LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LC_1RE0LC_1LG0RF_0RE1RF_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2048_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LC0LD_1LA1RE_0LF---_1LA1LG_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2048_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_0RF1LC_1LA1LG_1RC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2048_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD0LD_1RE1RB_1LF---_1LA0LG_0LA1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2048_14 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD0LG_1LE---_1LF1RE_0LG0LF_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1LD0RG_1RE---_1RF1LE_0RG0RF_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_2048_15 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD1RE_1RE---_0LA0RE_1LA1LG_0LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F E C [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2048_16 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD1RE_0LE0RD_0LA1LB_1RE---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2048_17 : ~halts (TM_from_str "1RB1LF_1LB1RC_1LA1LD_1RE0LD_0RE1RC_0LG1LA_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_2048_18 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0LG1RF_1RG0RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0RG1LF_1LG0LB_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2048_19 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LD0LB_1RE1LG_1RF0RF_0LA0RE_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_2048_20 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD1LC_1RE0RD_0LA0LD_0LB0RD_---1LB") c0.
Proof. solve_bec7_vm 1000%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2048_21 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2048_22 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_1LE1LD_1RA1LE_1LA0LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2048_23 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RB_1RC0LE_0LF1LC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_2048_24 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0RC_0LE0RB_0LA---_0LG1LF_1RB0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
