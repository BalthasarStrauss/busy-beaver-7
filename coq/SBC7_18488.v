(* SBC7_18488.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18488) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18488_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1RE1LD_1RC0LF_---1LA_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18488_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_1RB0LC_1RC---_0RF1RG_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_18488_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LB1RD_0LA0LC_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_18488_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LF1LA_0LA---_0RB0RG_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18488_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB0LD_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18488_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB0LD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18488_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB0LD_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18488_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB0LD_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18488_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB0LD_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18488_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB0LD_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_18488_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB0LD_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_18488_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB0LD_1RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18488_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB1LG_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18488_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB1LG_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_18488_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB1LG_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.
