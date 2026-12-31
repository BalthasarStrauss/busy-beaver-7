(* SBC7_13329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13329_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_0RB---_1RF1LB_0RB1LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_0LB---_1LF1RB_0LB1RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13329_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0RD_1LG1LB_1RE1RF_0RA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13329_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE1LD_0RA0RA_1RF1RD_1RD---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13329_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF0RD_---0RE_1LC1LG_0LG0LC_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF0LD_---0LE_1RC1RG_0RG0RC_1LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13329_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LG0LD_0RE0RG_1LF0RG_1LA---_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RG0RD_0LE0LG_1RF0LG_1RA---_1LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D B [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_13329_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RC1RD_0RA1LE_---0LF_1LA1LD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13329_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RE1LD_0LE1LD_1RE1RF_0RA0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13329_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RE1LD_0LE1LD_1RE1RF_0RA0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=- *)
Lemma sbc7_13329_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RE1LD_0LE1LG_1RE1RF_0RA0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13329_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RE1LD_0LE1RG_1RE1RF_0RA0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13329_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RE1RD_0LE1LD_1RE1RF_0RA0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13329_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RE1RD_0LE1LD_1RE1RF_0RA0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13329_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RF1RD_1LA1RE_1LF0RB_---0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0LF1LD_1RA1LE_1RF0LB_---0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13329_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RG1LD_0LE1LD_1RE1RF_0RA0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13329_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RG1RD_0LE1LD_1RE1RF_0RA0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
