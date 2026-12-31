(* SBC7_18046.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18046) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18046_00 : ~halts (TM_from_str "1RB---_0LC1LG_1LB0LD_1RE0LA_0RF1RG_0RB0RE_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_18046_01 : ~halts (TM_from_str "1RB---_0LC1LG_1LE0LD_1RA1LC_1RF1RE_0RG0LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18046_02 : ~halts (TM_from_str "1RB---_0LC1LG_1RD1LB_0RE0RG_0LA1RF_0RD0RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18046_03 : ~halts (TM_from_str "1RB---_0LC1RA_1RF0LD_0RE1LG_1LF1RC_0RD0RF_0LB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18046_04 : ~halts (TM_from_str "1RB---_0LC1RB_1LB0LD_1RE0LA_0RF0RF_0RG0RE_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_18046_05 : ~halts (TM_from_str "1RB---_0LC1RC_1LF0RD_0RE1RB_1RC1RG_1LD0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=110101 d1=101101 d1a=1 *)
Lemma sbc7_18046_06 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LD_0RE0LF_1RG1RA_0LC1LE_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18046_07 : ~halts (TM_from_str "1RB---_0LC1RD_1LG0LD_0RE0RA_1RF0RE_1LG0RD_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_18046_08 : ~halts (TM_from_str "1RB---_0LC1RD_1RG0LD_0RE0RF_0LF0RG_1LB1RA_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C F E [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18046_09 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_0RF0RG_1LB1RD_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18046_10 : ~halts (TM_from_str "1RB---_0LC1RE_1RB0LD_1LC1RD_1RF0RG_0RA1LB_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18046_11 : ~halts (TM_from_str "1RB---_0LC1RF_0LD0LD_0LE1LD_1RA1RF_1RC0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18046_12 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE0RB_0LF0RG_1RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18046_13 : ~halts (TM_from_str "1RB---_0LC1RF_0RD0LD_0LE1LD_1RA1RF_1RC0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_18046_14 : ~halts (TM_from_str "1RB---_0LC1RF_0RG0LD_0RE0RA_1LA0LG_1LE0RD_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
