(* SBC7_18052.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18052) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_00 : ~halts (TM_from_str "1RB---_1LC0RD_0RA0LD_0RE0LF_1LF0RA_1RC0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_01 : ~halts (TM_from_str "1RB---_1LC0RD_0RA0LD_0RE0LF_1LF0RA_1RC0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_02 : ~halts (TM_from_str "1RB---_1LC0RD_0RA0LD_0RE0LF_1LF0RA_1RC0LG_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_18052_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_1LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_04 : ~halts (TM_from_str "1RB---_1LC0RD_1RB0LD_0RE1LG_1LF0RA_1RC0LF_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_05 : ~halts (TM_from_str "1RB---_1LC0RD_1RC0LD_0RE0LF_1LC0RA_1RG0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_06 : ~halts (TM_from_str "1RB---_1LC0RD_1RC0LD_0RE0LF_1LC0RA_1RG0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_07 : ~halts (TM_from_str "1RB---_1LC0RD_1RC0LD_0RE1LF_1LC0RA_1RE1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_08 : ~halts (TM_from_str "1RB---_1LC0RD_1RC0LD_0RE1LF_1LC0RA_1RE1RG_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18052_09 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_0RC0LF_0RB1RF_0LG1RA_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_10 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_0RE1RF_1LF0RA_0RG0LG_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_11 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_0RE1RF_1LF0RA_1RG1LC_0LG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18052_12 : ~halts (TM_from_str "1RB---_1LC0RD_1RG0LD_0RE0LF_1LF0RA_1RC1LC_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_0RC0RG_1RC0LF_1RG0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18052_14 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1RC0RG_1RC0LF_1RG0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
