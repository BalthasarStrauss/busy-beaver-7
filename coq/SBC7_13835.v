(* SBC7_13835.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13835) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13835_00 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RG0LD_0LE0RE_1RF1LB_0RB---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1LG0RD_0RE0LE_1LF1RB_0LB---_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13835_01 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RG1RD_1RE0LG_1LA1RF_1LA---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13835_02 : ~halts (TM_from_str "1RB0LE_0LC1RD_0RF0LD_1LA1RF_0RD0LB_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13835_03 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0LD_1RC0RG_1RF0LE_0RB1LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13835_04 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LF0RD_1RE---_1LF0LG_0LG0LC_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13835_05 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LF0RD_1RE---_1LF0RA_0LG0LC_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13835_06 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LF0RD_1RE---_1LF0RA_1LG0LC_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_13835_07 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RB1LA_0RE1RF_1LB0RC_1LG---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LB1RA_0LE1LF_1RB0LC_1RG---_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13835_08 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RE0RD_1LA0RF_0RA0LB_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13835_09 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RE0RD_1LA0RF_0RA0LB_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13835_10 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RE0RD_1LA0RF_0RA0LB_0RB1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13835_11 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RF0RD_1LA0RG_0RA0LB_0RA---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13835_12 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RG1LA_0LC0RG_1LF0LB_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LG1RA_0RC0LG_1RF0RB_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13835_13 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RG1LA_0LC0RG_1LF0LD_1LB0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LG1RA_0RC0LG_1RF0RD_1RB0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13835_14 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LA1RD_0LB0RA_0RF0RG_1LC1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
