(* SBC7_18229.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18229) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18229_00 : ~halts (TM_from_str "1RB---_1RC1RE_0RD1LE_1LE0LG_0LF0RG_1RC0LC_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18229_01 : ~halts (TM_from_str "1RB---_1RC1RE_0RD1RC_1LE0RB_0LF0LA_1RD0LG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18229_02 : ~halts (TM_from_str "1RB---_1RC1RE_0RD1RC_1LE0RB_0LF0LA_1RD0LG_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18229_03 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RE_1LA0LE_1RG1LF_0RF0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18229_04 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RE_1LA0LE_1RG1LF_0RF0LC_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18229_05 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LE0LF_1LE0LG_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18229_06 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LE0LF_1LE0LG_0LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18229_07 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LF0LG_---0LE_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_18229_08 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LF0LG_0LA0LE_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [0;1;0] [1] [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_18229_09 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LF0LG_0LB0LE_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18229_10 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LF0LG_0LE0LE_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_18229_11 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LF0RA_0LA0LG_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [0] [1] [0;1;0] [1] [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18229_12 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LC_1RE1LC_0LA0RB_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18229_13 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LC_1RE1LC_0LG0RB_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18229_14 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
