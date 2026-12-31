(* SBC7_15051.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15051) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15051_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE1LB_1RF0LG_0RA1RD_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=111011 d1=111111 d1a=- *)
Lemma sbc7_15051_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_---1LD_1LA0RB_1RA0RF_1LF0LG_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [0;1;1] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15051_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0RB1LG_1RD0LF_0RB1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15051_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0RC1RA_1RF0LA_0LF1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15051_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC0LE_0RA0RG_0LE0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15051_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1RE1RA_1RF0LA_0LF1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15051_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0RD_1RG0LB_1RF0RG_0RB0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15051_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0RD_1RG0LB_1RF1RB_0RB0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15051_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE1LD_0LB0RF_1RA---_0RG0LB_1LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15051_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE1LD_0RB1LG_1RD0LF_0RB1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15051_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RD0LC_0LB1LA_1LA1RG_0RB1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15051_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RD0LC_0LB1LA_1LA1RG_0RB1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15051_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RD0LC_0LB1LA_1LF1RA_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15051_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RE0LD_1LB1RG_0RA0LE_0LE---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15051_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RE0LD_1LB1RG_0RA0LE_0LE---_0RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
