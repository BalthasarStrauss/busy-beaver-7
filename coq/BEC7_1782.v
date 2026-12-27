(* BEC7_1782.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1782) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1782_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LG1LD_1RE0LE_---0LB_1LE1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1782_01 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RC1LD_0LE1LF_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1782_02 : ~halts (TM_from_str "1RB0RA_1RC0RC_0LD0RD_0LF0LE_---1LC_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1782_03 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0RB_1LB0LE_1LG1LF_0LD---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1782_04 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB1RA_0RC1LE_0LF---_1LG0LF_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1782_05 : ~halts (TM_from_str "1RB0RA_1RC1LF_0LD0RA_0LF0LE_1LD1LE_1LB0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_1782_06 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0LE1LD_1RF---_1LG0LF_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat G A B [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1782_07 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_1RG0LF_---1RB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_1782_08 : ~halts (TM_from_str "1RB0RA_1RC1RD_0RD---_0LE0RA_1LF0LD_1LG0LE_1RA1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1782_09 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD1RC_1LG0LE_---1LF_0LC0LD_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1782_10 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LE_0LC0RA_1LC0LF_1RD0LD_1RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1782_11 : ~halts (TM_from_str "1RB0RB_0LC0RA_1RE1LD_1LC0LG_---1RF_1RB0RF_0LD1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1782_12 : ~halts (TM_from_str "1RB0RB_0RC---_1RD1RE_1LD0LA_0RD0LF_1LE1LG_1LE1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1782_13 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LD0RB_1LE1LG_1RA0LF_1LE1LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1782_14 : ~halts (TM_from_str "1RB0RB_1LC0RG_---0LD_1LE1LD_1RF0LE_0RF1RG_1LB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1782_15 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0LE_0RF---_0RG0RA_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0RE_0LF---_0LG0LA_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1782_16 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF1RD_1LE0RD_0LE0LC_1RA1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF1LD_1RE0LD_0RE0RC_1LA1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1782_17 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LD0LC_1RA0LE_1RF1LC_0RG---_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LD_1RD0RC_1LA0RE_1LF1RC_0LG---_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1782_18 : ~halts (TM_from_str "1RB0RB_1RC1RB_0RD0RG_1LE0RD_0LE0LF_1RA1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_0LD0LG_1RE0LD_0RE0RF_1LA1RF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1782_19 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF0RG_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF0LG_0RA1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1782_20 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RE0LD_1LC0LC_1LD1RF_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_0LE0RD_1RC0RC_1RD1LF_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1782_21 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RE0LD_1LC0LC_1LD1RF_1RA0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_0LE0RD_1RC0RC_1RD1LF_1LA0LB_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1782_22 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LD0LC_1RE0RB_1RF---_0LD1RG_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0RD0RC_1LE0LB_1LF---_0RD1LG_0LB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1782_23 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE0LD_1RE1LG_1LF1RD_0RA0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE0RD_1LE1RG_1RF1LD_0LA0RF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1782_24 : ~halts (TM_from_str "1RB0RD_0LC1RG_---0RD_0LE1RC_1LF0LF_1LA0LE_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.
