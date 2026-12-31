(* SBC7_18729.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18729) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18729_00 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD0RA_1RC1RE_0RG1LA_1LD0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18729_01 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD0RA_1RC1RE_0RG1LF_1LD0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18729_02 : ~halts (TM_from_str "1RB0LF_1RC0LE_0LC1RD_1RE---_0LF0RB_1LG1RF_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18729_03 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RB_1LB0RA_---0LA_1LG0RF_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18729_04 : ~halts (TM_from_str "1RB0LF_1RC0LF_0LC1RD_1RE---_0LF0RB_1LG1RF_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18729_05 : ~halts (TM_from_str "1RB0LF_1RC0LF_0LD0RG_1RF0RE_0RD---_1LB1RB_0LG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F D [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18729_06 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD---_1LE1RG_0LB0RC_0RD1LE_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18729_07 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RB_1LE0RA_0LA---_1LG0LD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18729_08 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RB_1LE0RA_0LB---_1LG0LD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18729_09 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18729_10 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB---_0LC0LD_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18729_11 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB---_1LE0LD_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18729_12 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB---_1LE0LF_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18729_13 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB0LA_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18729_14 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD0RG_1LE0RA_0LB0LA_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.
