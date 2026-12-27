(* BEC7_1924.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1924) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1924_00 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE0LE_1LC0LE_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1924_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE0LF_1LA0LB_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1924_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LB_1LE0LD_1LF0LG_1RC1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1924_03 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LE0LD_1LE1RB_1LF1LG_1RA1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1924_04 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD1LC_1LE---_1RA1LE_1RB0LG_1LE1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1924_05 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD1RF_1LE1RD_0RF0LE_0LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RF_1LD1LF_1RE1LD_0LF0RE_0RD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1924_06 : ~halts (TM_from_str "1RB0RA_1RC1LF_0LD0RA_1LG1LE_---0LF_1LD0LC_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1924_07 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LG0LE_0RC1LF_0LC---_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1924_08 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_1RF0LE_---1LC_1LB0LF_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1924_09 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_0RF1RC_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1924_10 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0LF_1LG1RE_0LC0LD_---1LE_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1924_11 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RD_1RE---_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LD_1LE---_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_1924_12 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RE0LD_0LC0LG_0RB1RF_1RB1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LE0RD_0RC0RG_0LB1LF_1LB1LC_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1924_13 : ~halts (TM_from_str "1RB0RB_1LC1LG_1RD0LD_1LE1RF_0RA0LE_1RD0RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RG_1LD0RD_1RE1LF_0LA0RE_1LD0LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1924_14 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA0LE_1RG1RF_0RE0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA0RE_1LG1LF_0LE0RE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1924_15 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA1LE_0RG1RF_0RC0RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA1RE_0LG1LF_0LC0LE_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1924_16 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF1RD_1LE0RD_0LE0LC_1RA0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF1LD_1RE0LD_0RE0RC_1LA0LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=0010 *)
Lemma bec7_1924_17 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0RE_1LF0LE_1LC0LB_1LG1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat C B B (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1924_18 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0RC_0LD0LE_1RF1LE_1RG1RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LG1LA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1924_19 : ~halts (TM_from_str "1RB0RC_0LC---_1RD0LC_0RE1RD_1LF1RF_1LC1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LD0RC_0LE1LD_1RF1LF_1RC1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1924_20 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1RG_1LE0RC_1RA0LF_0LE1LD_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1LD1LG_1RE0LC_1LA0RF_0RE1RD_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1924_21 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1RB1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1LB1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1924_22 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RD1LB_0LE0RD_1LF0LA_1RA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1924_23 : ~halts (TM_from_str "1RB0RC_1LC1LE_1LD1LD_1LA0LG_1RF0LE_0RF0RB_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_1924_24 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_1LF0LE_1RF1LG_1RA---_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LA_1RF0RE_1LF1RG_1LA---_1RE1RD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] [1;1;1] [0;0;1] 5000%N. Qed.
