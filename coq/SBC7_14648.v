(* SBC7_14648.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14648) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14648_00 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RF1LD_1LA0RE_1RC0LF_1LC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14648_01 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RF1LD_1LA0RG_1RC0RB_1LC0RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14648_02 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RF1LD_1LA0RG_1RC0RB_1LC1RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_14648_03 : ~halts (TM_from_str "1RB0RC_1LA1RF_---0LD_1LE0RB_1LB1LG_0RG1RC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [1] [0] [0;1;1] [0] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14648_04 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA0RD_1LE1LG_0LC0RE_1RE0LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_14648_05 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1LD_0LE0RG_0LF---_1RC1LG_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C F [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14648_06 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RB1LD_0LE---_1LA0LB_0LG1RD_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14648_07 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RB1LD_0LE---_1LA0RG_1LE1RC_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14648_08 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RB1LD_0LE0RG_1LA0LB_0LD1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14648_09 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RB1LD_0LE0RG_1LA0LB_1LD1RD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_14648_10 : ~halts (TM_from_str "1RB0RC_1LA1RF_1LG1LD_1LE1RE_0LB0RG_1RA---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [1] [1;0] [1] [1;0;0;1;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_14648_11 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RC1LD_1LE1RE_0LB0RG_1RA---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [1] [1;0] [1] [1;0;0;1;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14648_12 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RE0LD_1LC1RD_1RF0RB_1RA1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_14648_13 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RE1LD_1LE1RE_0LB0RG_1RA---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [1] [1;0] [1] [1;0;0;1;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14648_14 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RG0LD_0RE1LC_1LB---_1RC0RB_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
