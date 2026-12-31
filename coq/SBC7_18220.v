(* SBC7_18220.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18220) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18220_00 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LF1RE_1LF1RF_1RG0LB_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18220_01 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LF1RE_1LF1RG_1RE0LB_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18220_02 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LF1RE_1LF1RG_1RE0LG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18220_03 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1LE_1LE0LF_0LB0RF_0RA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18220_04 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1LF_1RE1RB_0LC1RG_0LB0RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18220_05 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_1LA0LE_1RG1LF_0RB1LF_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18220_06 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_1LA0LE_1RG1LF_0RF0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18220_07 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_1RF0LE_0RA0LF_0LG1RE_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18220_08 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_1RF0LE_0RA0LF_0LG1RE_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18220_09 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LE_1RA1LF_0RB1RF_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_18220_10 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1LC_1LE0LC_1RF0LA_1RG0RG_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18220_11 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1LE_0LE0LG_0LB0RF_1LE0RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18220_12 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1RE_1LB1RD_1RF1RG_0RB0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18220_13 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1RF_0LE1LB_1RA1RE_0RG---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18220_14 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1RG_1LE0RB_0LF0RE_0RB1LF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
