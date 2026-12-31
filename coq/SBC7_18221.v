(* SBC7_18221.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18221) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18221_00 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RG_0RF0LE_0RB0LC_1LC0RC_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G C [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_18221_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RG_1RE0LE_1LF0LC_1LC1LF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_18221_02 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RG_1RE0LE_1RF0LC_1LC1LF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18221_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LB1RC_1RF0RG_0RB0RE_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18221_04 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LB1RC_1RF1RG_0RB0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18221_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LB1RC_1RF1RG_0RB0RE_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18221_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LB1RD_1RF0RG_0RB0RE_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18221_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LB1RD_1RF1RG_0RB0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18221_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LB1RD_1RF1RG_0RB0RE_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_18221_09 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RC_0RE1LF_1LF1RB_0LG0RC_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18221_10 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RC_1LE0RB_1LA0LF_1RC1LG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18221_11 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RC_1LE0RB_1LA0LF_1RC1LG_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18221_12 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RC_1LE0RB_1LA0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18221_13 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18221_14 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
