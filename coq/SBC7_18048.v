(* SBC7_18048.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18048) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18048_00 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_0LE0RA_1RB0LF_1RG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18048_01 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LE_1RE1RA_1LF1RA_0LC0LG_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18048_02 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LE_1RE1RA_1LF1RA_0LC0LG_0RG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18048_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE0RG_1RB0LF_1RA1RC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18048_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE0RG_1RB0LF_1RA1RC_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18048_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE0RG_1RB0LF_1RE1LD_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_18048_06 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1RE1RA_0LF0LG_1LA1LG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18048_07 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18048_08 : ~halts (TM_from_str "1RB---_0RC0LE_0LD1RG_0LE1RD_0RF1LC_1LB0RB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_18048_09 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RC_1LB0RG_1LF0LA_0RG1LF_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18048_10 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LG_1RE0LE_1RA1RC_0RB0LD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C C [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18048_11 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_0LE0RG_1RB0LF_1RG1LD_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18048_12 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RG_0LE1RD_1RA1LF_1RD0RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18048_13 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18048_14 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_0LE0RF_1RG1LF_0LD0RG_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
