(* SBC7_17306.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17306) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17306_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA0LD_0RE1LE_0LF0LB_1RA1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17306_01 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RD0LC_1LE1RF_1LA0RC_0RE0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17306_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RE0LD_1RE0LF_1RB0LA_1LD1RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17306_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RE1RD_0RE0LC_1LF1RA_0LA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17306_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RA0LE_1LC0RF_1LF1RB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17306_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LE1LD_0RE1LE_1LF0RF_1RA0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RE1RD_0LE1RE_1RF0LF_1LA0RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17306_06 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RA1RD_0RF1LE_0LC0LD_0LC0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17306_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RC1RD_1RA1LE_0RF0LD_0LB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17306_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RC1RD_1RF1LE_0RA0LD_1RB0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17306_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17306_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_1RE1LF_1RB0RG_0RA0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17306_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1LD_0LB1LD_1LD0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17306_12 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1RD_0LB1LD_1RC0RF_0RA0RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17306_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_0RE1LB_1RC1RG_---0RA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17306_14 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_0RE1LB_1RC1RG_---0RA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
