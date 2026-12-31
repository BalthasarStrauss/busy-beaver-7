(* SBC7_13751.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13751) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_13751_00 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD1RA_1LE0LF_1LG1LD_---0RA_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1LD1LA_1RE0RF_1RG1RD_---0LA_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_13751_01 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD1RA_1LE0LF_1RA1LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1LD1LA_1RE0RF_1LA1RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13751_02 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD1RD_1LB0RF_0LA1RD_1RG0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13751_03 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD1RD_1LB0RF_0LA1RD_1RG0RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13751_04 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD1RD_1LB0RF_0LA1RD_1RG0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13751_05 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD1RD_1LB0RF_0LA1RD_1RG0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_13751_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RB_1LE1RE_1LA0RC_0RG0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=00 d1=10 d1a=11 *)
Lemma sbc7_13751_07 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RD_1LE0RG_1LB---_0RD0LA_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1] [0] [0;0] [1;0] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13751_08 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_0LB0LA_1LE1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13751_09 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_1LB---_1LC0LD_0RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G C [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13751_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE0RA_1LB---_1LC0LD_0RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G C [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13751_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RG_1LE1LG_1LB---_1LC0LD_0RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G C [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_13751_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD1LE_1LE0LC_1LA1RG_1RE1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13751_13 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD1RA_1LE0RA_1LB0LG_0RA1LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C B [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13751_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0LE_1RB0LB_1RA0RE_1RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
