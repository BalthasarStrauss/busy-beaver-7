(* SBC7_18480.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18480) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18480_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB0LB_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18480_01 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB0LF_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18480_02 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB0LF_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18480_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18480_04 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18480_05 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18480_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18480_07 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD1LG_1LE0RA_0LB---_1LE0LD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18480_08 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD1LG_1LE0RA_0LB---_1LE0LF_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18480_09 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA---_1RF1LE_0RE0LC_1RG0RF_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18480_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RD_1RB1LE_0RB0LG_1LA1RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18480_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RD_1RB1LE_0RB1LG_1LA1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18480_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RD_1RB1LE_0RB1LG_1LA1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18480_13 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RD_1RB1LE_0RB1LG_1LA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18480_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RD_1RB1LE_0RE0LC_---1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
