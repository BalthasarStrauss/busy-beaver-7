(* SBC7_18731.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18731) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18731_00 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD0RG_1LE0RA_0LG0LB_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18731_01 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD0RG_1LE0RA_0LG0LB_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_18731_02 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RG_1LE---_0LA1RB_0LE0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18731_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_1RE1RD_0RF1LC_0LG0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A B [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18731_04 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RF_---1RE_1LA---_1RB1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18731_05 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RF_0RG1RE_1LA1LG_1RB1LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18731_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RF_1RE0RC_1LA---_1RB1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18731_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LC_1LE1RG_1LA0LG_1RB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18731_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LC_1LE1RG_1LA0LG_1RB0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18731_09 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LC_1LE1RG_1LA0LG_1RB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18731_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LC_1LE1RG_1LA1LA_1RB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18731_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LC_1LE1RG_1LA1LA_1RB0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18731_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LC_1LE1RG_1LA1LF_1RB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18731_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LC_1LE1RG_1LA1LF_1RB0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18731_14 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RD_1LE0RG_1LA---_0LC0LE_0LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.
