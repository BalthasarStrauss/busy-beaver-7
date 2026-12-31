(* SBC7_18228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18228_00 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RG_1LE0LD_1RF0LD_0LA0RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18228_01 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RG_1LE0LD_1RF0LD_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18228_02 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RG_1RF0LE_1LD0LE_0LA0RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18228_03 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RG_1RF0LE_1LD0LE_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18228_04 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1LG_1RE0RD_1LF0RC_1RB0LC_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18228_05 : ~halts (TM_from_str "1RB---_1RC1RB_0LD0RG_1LE1RD_1LA0LF_0LC0RC_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18228_06 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RD_0RB1RE_0LG1LF_1LA0LE_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18228_07 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RD_0RB1RE_0LG1LF_1LA0LE_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18228_08 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RD_0RB1RE_1LG1LF_1LA0LE_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18228_09 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1LA0LE_0LG1LD_0RB1RE_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18228_10 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1LA0LE_0LG1LD_0RB1RE_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18228_11 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1LA0LE_1LG1LD_0RB1RE_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18228_12 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1LG_1RE0RD_1LF0RC_1LA0LC_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18228_13 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_1RE0RA_1LF0LG_0LB0LE_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D E [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18228_14 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RC_1LE1RB_0LF1RA_1RE0LG_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
