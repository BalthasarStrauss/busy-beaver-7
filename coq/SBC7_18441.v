(* SBC7_18441.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18441) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18441_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RG1RD_1LA1LB_1RF1RA_1RC1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18441_01 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RG1RD_1LA1LB_1RF1RA_1RC1RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18441_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_0RB1RF_1RC---_1RG0RD_0LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18441_03 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_1RE1LF_1RC0LG_0RF0LC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18441_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_1RE1LF_1RC1LG_0RF0LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18441_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_1RE1LF_1RC1RG_0RF0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18441_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_0RB1LB_1RF1RA_1RG1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18441_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_0RB1LB_1RF1RA_1RG1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_18441_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_0RB1LB_1RF1RA_1RG1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_18441_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_0RD1LB_1RF1RA_0RG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_18441_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_0RD1LB_1RF1RA_1RG1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_18441_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_0RD1LB_1RF1RA_1RG1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_18441_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_0RD1LB_1RF1RA_1RG1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_18441_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_1LA1LB_1RF1RA_1RG1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18441_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_1LA1LB_1RF1RA_1RG1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
