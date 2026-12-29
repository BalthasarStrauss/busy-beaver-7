(* SBC7_6534.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6534) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6534_00 : ~halts (TM_from_str "1RB0RG_0LC1LA_0RG0LD_0LE---_1RF1LB_0RB1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RA_0LG0RD_0RE---_1LF1RB_0LB1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6534_01 : ~halts (TM_from_str "1RB0RG_0LC1LA_0RG0LD_0LE---_1RF1LB_0RG1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RA_0LG0RD_0RE---_1LF1RB_0LG1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6534_02 : ~halts (TM_from_str "1RB0RG_0LC1LA_0RG0LD_0LE1LF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RA_0LG0RD_0RE1RF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6534_03 : ~halts (TM_from_str "1RB0RG_0LC1LA_1RD0LD_0RE0LE_1LB1RF_0RG---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6534_04 : ~halts (TM_from_str "1RB0RG_0LC1LA_1RD0LD_0RE1RB_1LB1RF_0RB1RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6534_05 : ~halts (TM_from_str "1RB0RG_0LC1LA_1RD1LB_0RE0LA_1LB1RF_0RB1RD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6534_06 : ~halts (TM_from_str "1RB0RG_0LC1LA_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_6534_07 : ~halts (TM_from_str "1RB0RG_0LC1LB_0LD1LB_1RD1RE_0RF0RA_1LB1RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_6534_08 : ~halts (TM_from_str "1RB0RG_0LC1LB_0LD1LB_1RD1RE_0RF0RA_1RA1RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_6534_09 : ~halts (TM_from_str "1RB0RG_0LC1LB_0LD1LB_1RD1RE_0RF0RA_1RB1RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_6534_10 : ~halts (TM_from_str "1RB0RG_0LC1LB_0LD1LB_1RD1RE_0RF0RA_1RB1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_6534_11 : ~halts (TM_from_str "1RB0RG_0LC1LB_0LD1LB_1RE1LA_0RF---_0RA0LB_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RB_0RD1RB_1LE1RA_0LF---_0LA0RB_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6534_12 : ~halts (TM_from_str "1RB0RG_0LC1LB_0RD1LA_1LE0LB_1RF0RG_1LC0RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RB_0LD1RA_1RE0RB_1LF0LG_1RC0LE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6534_13 : ~halts (TM_from_str "1RB0RG_0LC1LB_0RD1LA_1LE0LD_1RF0RG_1LC0RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RB_0LD1RA_1RE0RD_1LF0LG_1RC0LE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6534_14 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RD1LA_0RE1RF_0RA0RD_1RG---_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
