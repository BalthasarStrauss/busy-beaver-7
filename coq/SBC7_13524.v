(* SBC7_13524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13524_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_0RG0LD_1LE0RC_0LF---_1RG0LB_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13524_01 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1LE1RF_0RD---_1RG0RE_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D E [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13524_02 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1LE1RF_0RD0LG_1RB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13524_03 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1RE---_1RG0RF_0RD1LG_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13524_04 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1RE---_1RG0RF_1LE0RD_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13524_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1RE---_1RG1RF_1LF0RB_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13524_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1RE0LB_1RB0RF_0RG---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13524_07 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1RE0LB_1RB0RF_0RG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13524_08 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1RE0LC_1RB0RF_0RG---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13524_09 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1RE0LC_1RB0RF_0RG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13524_10 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1RE0LG_1RB0RF_0RG---_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13524_11 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1RC_0LE---_1RF0RF_1RG1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13524_12 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1RC_1LE---_1RF0RF_1LA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13524_13 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1RC_1LE---_1RF0RF_1RC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13524_14 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1RC_1LE---_1RF0RF_1RG1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
