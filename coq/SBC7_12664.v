(* SBC7_12664.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12664) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12664_00 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC1RF_0RD1RB_0LG1RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12664_01 : ~halts (TM_from_str "1RB---_1LC0RC_1RD1LA_1LD1LE_1LF1LG_0LB0LE_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LD1RA_1RD1RE_1RF1RG_0RB0RE_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12664_02 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_1RB1LF_1LC1RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_12664_03 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0LE0LB_1RF0RB_0RG0RB_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12664_04 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1RD_0RG0LE_1LF1RE_1RC0LD_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12664_05 : ~halts (TM_from_str "1RB---_1LC0RD_0RC0LD_0RE0LF_0LF0RA_1LG1RC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12664_06 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LC_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12664_07 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0LD_0RE0LB_0LF0RA_1LG0RC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12664_08 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0LD_0RE0LF_0LF0RA_1LG0RC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12664_09 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0RC_1LE0LA_0LF0RG_0RC1LD_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RA0LC_1RE0RA_0RF0LG_0LC1RD_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12664_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LD1LC_1LE0LG_0RF1LB_1RA0LF_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RD1RC_1RE0RG_0LF1RB_1LA0RF_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G C [1] [0] [1;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12664_11 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0LD_0RE1LF_0LC0RA_1RE1RG_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12664_12 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RB_0RE0LB_1RC1RD_1RE1RG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12664_13 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RD_0RF0LE_0RB0LE_1RG1RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12664_14 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0LD_0RE0LC_1LF0RA_0RD1RB_1RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
