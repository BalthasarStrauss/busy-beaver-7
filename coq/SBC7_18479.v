(* SBC7_18479.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18479) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18479_00 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18479_01 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18479_02 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0RG_1LA0LE_1LA1RF_0RB0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18479_03 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0RG_1LA0LE_1LA1RF_0RB0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18479_04 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0RG_1LB0RE_1RC1LF_0RA0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18479_05 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0RG_1LB0RE_1RC1LF_0RA1LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18479_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RB_1LE0RA_0LB---_1LG0LD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18479_07 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18479_08 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RF_1LC0LE_1LA0LG_1LA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18479_09 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB---_0LC0LD_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18479_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB---_1LE0LD_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18479_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB---_1LE0LF_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18479_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB0LA_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18479_13 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB0LA_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18479_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB0LB_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.
