(* SBC7_13457.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13457) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13457_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE0LG_1RB0RF_0RG---_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13457_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE0RB_1RG1RF_1LD---_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13457_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1LG_1RB0RF_0RB---_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13457_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1LG_1RB0RF_0RB---_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13457_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1LG_1RB0RF_0RG---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13457_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RA_0LD1RF_0LG---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13457_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RG_1LD0RF_0RB---_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13457_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RG_1RB0RF_0RB---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13457_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RG_1RB0RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13457_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1RE1RA_0LD0RF_0RB---_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13457_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0RG_1LE1RF_0LF---_0RC0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13457_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LB_1RE0LB_1RF0RE_0RA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D E [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13457_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LB_1RE1RA_0LC0RF_0RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13457_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LB_1RE1RA_0LC0RF_0RB0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13457_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LB_1RE1RA_0LD0RF_0RB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
