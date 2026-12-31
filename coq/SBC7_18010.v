(* SBC7_18010.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18010) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18010_00 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD---_1LA0RG_1RF1LE_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18010_01 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LG_1LE1RA_---1LF_0LA0RF_0LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18010_02 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RF_0LE0LC_1RF0LC_1RG---_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18010_03 : ~halts (TM_from_str "1RB0LC_1LA---_0LD1LC_1RD1RE_1RA0RF_0RG0RD_1LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18010_04 : ~halts (TM_from_str "1RB0LC_1LA---_0RC1LD_1LE0LC_1RF0RC_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18010_05 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1LD_1LE0LC_1RF0RC_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18010_06 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RF_1RE1LG_1RC0RE_0RA0RD_0LC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18010_07 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RD_0LE1RG_0LF1LE_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18010_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_1RE0RD_1LC1RF_1RA0RC_0LE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18010_09 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LC_0RE1LA_0LB1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18010_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD---_1RC1LE_1RF1RG_1RB0RG_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18010_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LG_1RB0RF_0RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18010_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE0LG_1RB0RF_0RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18010_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RG_1RB0RF_0RB---_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18010_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RG_1RB0RF_0RB1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
