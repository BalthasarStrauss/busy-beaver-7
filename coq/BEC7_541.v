(* BEC7_541.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 541) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_541_00 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LG0LE_1LG1LF_1RB---_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_541_01 : ~halts (TM_from_str "1RB0RB_0LC0RA_0LE0LD_1RE1LF_1RA1LG_---0LG_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_541_02 : ~halts (TM_from_str "1RB0RB_0LC1RB_1RF0RD_1LE1RD_1LC0LE_---1RG_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LB_1LF0LD_1RE1LD_1RC0RE_---1LG_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_541_03 : ~halts (TM_from_str "1RB0RB_0LC1RB_1RF1RD_1LE0RD_0LE1LC_---1RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LB_1LF1LD_1RE0LD_0RE1RC_---1LG_1LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_541_04 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD0RB_0LD0LE_1RF1RC_1RG---_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD0LB_0RD0RE_1LF1LC_1LG---_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_541_05 : ~halts (TM_from_str "1RB0RB_0RC1RE_1RD0LA_1LE1RC_1RA1RF_---1LG_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LE_1LD0RA_1RE1LC_1LA1LF_---1RG_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_541_06 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RF1LD_1RE0LB_---0RA_1RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RD_1LF1RD_1LE0RB_---0LA_1LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_541_07 : ~halts (TM_from_str "1RB0RB_1LC0LF_1LE1LD_0LE---_0RB0LA_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_541_08 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LF0LD_1LE0RF_1LB1RF_1RG0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1RF0RD_1RE0LF_1RB1LF_1LG0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_541_09 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RA_1LE1LD_0RF0LE_0LC0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD0LA_1RE1RD_0LF0RE_0RC0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_541_10 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0RA_1LE1RA_0LG0LF_1LG0LF_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1LD0LA_1RE1LA_0RG0RF_1RG0RF_1LC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_541_11 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LF_0RC1LE_0LE0LC_0RA0LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0RF_0LC1RE_0RE0RC_0LA0RG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_541_12 : ~halts (TM_from_str "1RB0RB_1RC1RB_0RD0RG_1LE0RD_0LE0LF_1RA1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_0LD0LG_1RE0LD_0RE0RF_1LA1RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_541_13 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1RG_0LE1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1LG_0RE1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_541_14 : ~halts (TM_from_str "1RB0RC_0RC0RA_1RD0LG_1LE1RC_1LF0LE_0RB0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_1LD0RG_1RE1LC_1RF0RE_0LB0RC_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_541_15 : ~halts (TM_from_str "1RB0RC_1LA---_1RE0RD_1LE1RC_1LF1RA_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LE0LD_1RE1LC_1RF1LA_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_541_16 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1RG_0LA1RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1LG_0RA1LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_541_17 : ~halts (TM_from_str "1RB0RC_1LC---_0RG1RD_1LE0RD_0LE0LF_1LC1RD_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LG1LD_1RE0LD_0RE0RF_1RC1LD_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_541_18 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1LE1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1RE1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_541_19 : ~halts (TM_from_str "1RB0RC_1LC1RB_0LD0LC_0RE0LB_1RF0RF_0RA0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_0RD0RC_0LE0RB_1LF0LF_0LA0LG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C D [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_541_20 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RE0LD_1RE0LF_1RA0RG_1LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LC_1LE0RD_1LE0RF_1LA0LG_1RD0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_541_21 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_1LE0LD_1RF1LG_1RD1RF_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LA_1RE0RD_1LF1RG_1LD1LF_1RE1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_541_22 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_1LG0LE_0RC1LF_1LE1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LA_1RG0RE_0LC1RF_1RE1RD_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] [1;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_541_23 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD1RC_0RE0LD_1LF1RE_1LA1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD1LC_0LE0RD_1RF1LE_1RA1RG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_541_24 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RA1LC_0RE1RD_1LF0RF_0RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_1LA1RC_0LE1LD_1RF0LF_0LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
