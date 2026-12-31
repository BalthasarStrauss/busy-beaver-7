(* SBC7_18742.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18742) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18742_00 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LE_1LE---_0RA1LA_1LA0LE_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18742_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LC0LD_---1RE_0RA0RG_1LA1RF_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18742_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RD_0RE0LD_1LF1RA_0LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18742_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RD_0RF1LE_0LC0RA_1LE1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18742_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RE_1RG0LE_0RG0RF_0LB---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18742_05 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RF_0LE1LE_1RA0RF_0RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18742_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RG_0RE0LD_1LF1RA_0LC1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18742_07 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RG_0RE0LD_1LF1RA_0LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18742_08 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD1RE_---0LC_0RA0RG_1LA1RF_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18742_09 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0LD_0LE0RF_1LA1RE_0RB0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18742_10 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0LD_0LE0RG_1LA1RE_---0LD_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18742_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0LD_0LE0RG_1LA1RE_---0LD_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18742_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1LE_0LC---_0RA1LA_1LA0LE_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18742_13 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1LE_0LC---_0RA1LA_1LG0LE_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18742_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1LE_0LE---_0RA1LA_1LA0LE_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
