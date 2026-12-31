(* SBC7_18672.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18672) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18672_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RF1LD_1RE1RG_0RB0RE_1LA0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18672_01 : ~halts (TM_from_str "1RB0LF_0LC0RE_---0RD_1LA0RF_1RD0LC_1RE1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_18672_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LC1LD_1LA1RD_1RG1RA_---1LB_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18672_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LE0RD_0RB1LA_1RC1RF_1LA0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18672_04 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LE0RD_0RB1LA_1RC1RF_1LA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18672_05 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LE0RD_0RB1LA_1RC1RF_1LA1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18672_06 : ~halts (TM_from_str "1RB0LF_0LC0RE_0RA1LD_1LA1RD_1RG1RD_1LG---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18672_07 : ~halts (TM_from_str "1RB0LF_0LC0RE_0RC0LD_1LA0RF_1RD---_1RG1LC_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18672_08 : ~halts (TM_from_str "1RB0LF_0LC0RE_0RC0LD_1LA0RF_1RD0LG_1RE1LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18672_09 : ~halts (TM_from_str "1RB0LF_0LC0RE_0RC0LD_1LA0RF_1RD0RG_1RE1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18672_10 : ~halts (TM_from_str "1RB0LF_0LC0RE_0RC0LD_1LA0RF_1RD1LG_1RE1LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18672_11 : ~halts (TM_from_str "1RB0LF_0LC0RE_0RC0LD_1LA0RF_1RD1RG_1RE1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18672_12 : ~halts (TM_from_str "1RB0LF_0LC0RE_0RD1RC_1LE1RA_0LA1RG_0RB1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18672_13 : ~halts (TM_from_str "1RB0LF_0LC0RE_0RD1RC_1LE1RA_0LA1RG_0RD1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18672_14 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_0RB0RG_1RC---_0RG1RF_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
