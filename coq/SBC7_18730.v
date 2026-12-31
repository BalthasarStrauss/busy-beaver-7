(* SBC7_18730.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18730) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18730_00 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB0LB_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18730_01 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB0LB_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18730_02 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB0LF_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18730_03 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB0LF_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18730_04 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18730_05 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18730_06 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18730_07 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB0RC_1LE0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18730_08 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1LG_1LE0RA_0LB---_1LE0LD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18730_09 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1LG_1LE0RA_0LB---_1LE0LF_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_18730_10 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1RG_1LE---_0LA0RG_0LE0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_18730_11 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD0RG_1LE0RA_0LA0LB_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_18730_12 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD0RG_1LE0RA_0LA0LB_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18730_13 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD0RG_1LE0RA_0LB0LB_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18730_14 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD0RG_1LE0RA_0LB0LB_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.
