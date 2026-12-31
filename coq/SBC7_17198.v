(* SBC7_17198.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17198) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17198_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA1RD_0RA1LE_0RF1LE_---0LG_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17198_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RB0LD_0RE1LD_1RA0LB_0RB---_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17198_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RC1RD_0RF1LE_0RA0LD_0LG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17198_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RC1RD_0RF1LE_0RG0LD_0LG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17198_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD0LB_0LC1RE_1RF0RA_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17198_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD0LB_1RA0RE_1LD1RF_0RC0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_17198_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_1LC1LG_0LA0RC_1RA---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1LE0RD_1RC1RG_0RA0LC_1LA---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=111 d1=100 d1a=- *)
Lemma sbc7_17198_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE1LD_1LB0LB_0RA1RA_---1RE_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;1] [1] [1;1;1] [1;0;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17198_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RF1RD_0RE1LD_1RA0LB_1LB0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17198_09 : ~halts (TM_from_str "1RB1RF_1LC1LA_---0LD_1LE1LE_1LA0LG_0LB0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_---0RD_1RE1RE_1RA0RG_0RB0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17198_10 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LC0LD_1LE1LG_1LA1LC_0LB0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_0RC0RD_1RE1RG_1RA1RC_0RB0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17198_11 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LD0RC_1RE1LF_0RB0LG_0LE1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_0RD0LC_1LE1RF_0LB0RG_0RE1RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17198_12 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LE0LD_1RE---_0LB1LB_1RG0RF_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_0RE0RD_1LE---_0RB1RB_1LG0LF_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17198_13 : ~halts (TM_from_str "1RB1RF_1LC1LA_0RG0LD_0LE1LF_1LA---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17198_14 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LE0LD_0LC1LC_0LF0LA_0RG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_1RE0RD_0RC1RC_0RF0RA_0LG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
