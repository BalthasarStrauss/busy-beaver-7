(* SBC7_12349.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12349) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12349_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1LC0LC_0LF1LE_1RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12349_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1LC0LD_0LF1LE_1RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12349_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1LC1RA_1LF1LE_1RD---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12349_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1LC1RA_1LF1LE_1RD---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12349_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1RE---_1RF0LG_0LB0RB_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12349_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1RE---_1RF0LG_1LD0RB_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12349_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF0LD_0RE1LA_0LC1RB_1LA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF0RD_0LE1RA_0RC1LB_1RA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12349_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF0LD_1LE---_0LB0LG_1RG1LB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF0RD_1RE---_0RB0RG_1LG1RB_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_12349_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF1LD_0LE---_1LB0RD_1RB0LD_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF1RD_0RE---_1RB0LD_1LB0RD_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_12349_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF1LD_0LE---_1LB1LB_1RB0LD_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF1RD_0RE---_1RB1RB_1LB0RD_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_12349_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF1LD_0LE---_1LB1LB_1RB0LD_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF1RD_0RE---_1RB1RB_1LB0RD_0LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_12349_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF1LD_0LE---_1RD1LB_1RB0LD_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF1RD_0RE---_1LD1RB_1LB0RD_0LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_12349_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF1LD_0LE---_1RD1LB_1RB0LD_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF1RD_0RE---_1LD1RB_1LB0RD_0LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12349_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF1RD_0LE1LE_0RB0LC_1RB0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF1LD_0RE1RE_0LB0RC_1LB0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12349_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF1RD_0LE1LE_0RB0LC_1RB0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF1LD_0RE1RE_0LB0RC_1LB0RD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
