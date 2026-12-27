(* BEC7_317.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 317) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_317_00 : ~halts (TM_from_str "1RB1LF_0LC---_1RD1LC_1RE0RD_1LA0LC_0LG0LC_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_317_01 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE0LF_1RC0LA_1LA0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_317_02 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RG1LD_1LE0LF_1RC1RA_1LA0LG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_317_03 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_1RE0RD_0LC1RD_0LG0LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_317_04 : ~halts (TM_from_str "1RB1LF_0LC1RE_---0LD_1LA1LD_0RA0RE_0LF0LG_1RB1LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_317_05 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1LC_1RE0RD_1LA0LC_0LG1RE_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_317_06 : ~halts (TM_from_str "1RB1LF_0RC1LC_1RD1RG_1RE0RF_1LF1RE_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_1LD1LG_1LE0LF_1RF1LE_0RA0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_317_07 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD1LG_0LE0RD_0LA1RE_1LB---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_317_08 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RB_0LD1LA_1LE1RB_0RG1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LB_0RD1RA_1RE1LB_0LG1RG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_317_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE1LD_1LA0RD_0LF0LG_0LG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_317_10 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LE0LD_1LC1LB_1RA1RF_1LD1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0RE0RD_1RC1RB_1LA1LF_1RD1LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [1;0;1] [1;1;1] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_317_11 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LE1RD_1RC0RC_0LA0LE_0RB1RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LF_1RE1LD_1LC0LC_0RA0RE_0LB1LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_317_12 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RG_1RE1RD_1LA0RC_1RE0LF_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LG_1LE1LD_1RA0LC_1LE0RF_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_317_13 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RB_0LA0LE_0LF1LB_1LA0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_317_14 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0RC_1LA1RG_1LF0RE_0LF0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD0LC_1RA1LG_1RF0LE_0RF0RA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_317_15 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RC_0LE1RF_1RF1LA_0LA1RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_317_16 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LG0LA_0RG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_317_17 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_1LE1LE_0RF1LG_---0LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_317_18 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD---_1RE0RG_1LF0RA_1RB1LB_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_1LD---_1LE0LG_1RF0LA_1LB1RB_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_317_19 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA1LE_---0RF_0RE0LD_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_317_20 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1RD1LE_1RF0LF_1RC1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_317_21 : ~halts (TM_from_str "1RB1LG_0RC0RD_0RD0RB_1LE0LG_1LF1RG_1LD---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_317_22 : ~halts (TM_from_str "1RB1LG_0RC1LF_0LD0RB_0LE---_1RA1LC_0LG0LA_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_317_23 : ~halts (TM_from_str "1RB1LG_1LC---_1LD1RC_0LE0LD_1RE0RF_1LD1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RD1LC_0RE0RD_1LE0LF_1RD1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_317_24 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD0LC_1LA0LE_1RF0RB_1LD1RE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
