(* SBC7_16863.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16863) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16863_00 : ~halts (TM_from_str "1RB1RD_1LC0RC_---1RD_0RF0LE_1LA1LE_1RA0RG_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16863_01 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0RA_0RB---_1RD0LF_0LG0LE_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0LA_0LB---_1LD0RF_0RG0RE_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16863_02 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LG1RD_0RB0LE_0LA0LF_0LG---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RG1LD_0LB0RE_0RA0RF_0RG---_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16863_03 : ~halts (TM_from_str "1RB1RD_1LC0RC_0RG0LD_0LE---_1RF0LF_0RA1LF_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=100101 d1=111101 d1a=11 *)
Lemma sbc7_16863_04 : ~halts (TM_from_str "1RB1RD_1LC0RC_1LA1RD_0RG0RE_0LF---_0LC0LD_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C A [0] [0] [0;1] [0] [1;0;0;1;0;1] [1;1;1;1;0;1] [0;1;0;1;0;1] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16863_05 : ~halts (TM_from_str "1RB1RD_1LC0RC_1LF1RD_0RF0LE_0RC0LE_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_16863_06 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RB0RA_1LE0RG_---0LF_1LG1RG_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B D [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16863_07 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LE0RA_0LE1LF_1RF1LB_0RB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LD_0RE0LA_0RE1RF_1LF1RB_0LB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16863_08 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LF0RB_1RE0LB_0RB0RG_0LA1LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16863_09 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LG0RA_0RE---_1RF0LB_1RG1RD_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16863_10 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LA0LC_1RB1LE_0RB0LF_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LD_1RA0RC_1LB1RE_0LB0RF_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16863_11 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RA0LD_0RE0LF_0LC1RA_0RG1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16863_12 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RA0LD_1RE0LF_1RB1RG_1LC1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16863_13 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RA1LC_0RE0LE_1LF0LC_0RG0RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16863_14 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RA1LC_0RE0LE_1LF0LC_0RG0RF_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.
