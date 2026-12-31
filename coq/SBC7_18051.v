(* SBC7_18051.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18051) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18051_00 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0RD_1LG1LB_0RG1RF_1RE0RE_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18051_01 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1LF_0LB1RA_1RE0RG_0RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18051_02 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1LG_0LB1RA_0RD0RF_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18051_03 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1LG_0LB1RA_0RD0RF_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18051_04 : ~halts (TM_from_str "1RB---_1LC0LF_1RF0RD_0LB0LE_0RF0RE_1LD0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18051_05 : ~halts (TM_from_str "1RB---_1LC0LG_1LE1RD_0RF1LE_1RF0LE_0LC1RA_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18051_06 : ~halts (TM_from_str "1RB---_1LC0LG_1LG0LD_1RE0LD_0RF1RF_0LB1RA_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18051_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE1RA_0LC1LB_1LG1RA_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18051_08 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_0LE1RA_1LC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18051_09 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LG_0LF1RA_0RA1RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18051_10 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RA_0RF1LB_1RD1LG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18051_11 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0LD_0RE0LG_1LF0RA_1RC1RD_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18051_12 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0LD_0RE1LG_1LF0RA_1RC0LF_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18051_13 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0RD_0RF1LC_1RD0LG_0LB1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18051_14 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE0LF_0LC0RA_1RG0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
