(* BEC7_067.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 67) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_067_00 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1RG_0RF1LE_1LD0LE_1LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD1LG_0LF1RE_1RD0RE_1RA0LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_067_01 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_1LF1RC_1LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_067_02 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0RG_0LD0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_067_03 : ~halts (TM_from_str "1RB0RB_0RC0LF_0RD0LA_1LE---_1LF1RE_1LG0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_0LD0RA_1RE---_1RF1LE_1RG0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_067_04 : ~halts (TM_from_str "1RB0RB_0RC1LG_1RD1RB_1LE1RD_0LF0LE_0RA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RG_1LD1LB_1RE1LD_0RF0RE_0LA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_067_05 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RC_0LE0LD_1RF1LE_---1RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LC_0RE0RD_1LF1RE_---1LG_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_067_06 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LC1LD_1RD1RE_0RF0RB_1LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_0RC1RD_1LD1LE_0LF0LB_1RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_067_07 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LE_0RE0LC_1RC1LF_0LG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_067_08 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD0RC_0LD0LE_0RA0LF_0RG0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD0LC_0RD0RE_0LA0RF_0LG0RA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_067_09 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RC_0RE0LD_0LC1RF_0RG---_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LC_0LE0RD_0RC1LF_0LG---_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_067_10 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LD1RC_0RB0LD_1RA0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_1RD1LC_0LB0RD_1LA0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_067_11 : ~halts (TM_from_str "1RB0RC_1RC0RB_1LD1RC_0RA0LE_0LD1LF_1LE0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_067_12 : ~halts (TM_from_str "1RB0RC_1RC1LE_0LD0RA_---0LE_1LB1RF_0LG0LD_0LB1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_067_13 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_0RE0RG_---1LF_1LG1RA_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_0LE0LG_---1RF_1RG1LA_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_067_14 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA0LB_1RE0RG_1RC1LF_0LA0RA_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_067_15 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LD0LB_1RA0RA_1RB1LF_0LG1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_067_16 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_---1LE_1RC0LE_0RG0LF_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_---1RE_1LC0RE_0LG0RF_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_067_17 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA0LC_1LC1RD_0RF---_0LG1RF_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LE_1RA0RC_1RC1LD_0LF---_0RG1LF_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_067_18 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE1LF_1RA0RA_1LG0LE_---0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_067_19 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_067_20 : ~halts (TM_from_str "1RB0RE_1LC---_1RF1LD_1LE0RG_1LC0LE_1RD0RF_0RA1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_067_21 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA1LF_1RD0RB_1LC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LA1RF_1LD0LB_1RC1RG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_067_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0LE0LC_0RF1LD_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0RE0RC_0LF1RD_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_067_23 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RB_1RE0LA_1LF1RE_0LG0LF_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD0LB_1LE0RA_1RF1LE_0RG0RF_1RB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_067_24 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD0RE_0LB0LE_0RA1LD_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F E A [0] [0] [0;1] [0;1] 5000%N. Qed.
