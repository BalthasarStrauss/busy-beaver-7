(* SBC7_16897.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16897) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16897_00 : ~halts (TM_from_str "1RB1RD_1RC0RF_0RD0LB_1LE1RA_1LF0RG_0RC0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16897_01 : ~halts (TM_from_str "1RB1RD_1RC0RF_0RD1RC_1LD1LE_---0LF_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0LD1LC_1RD1RE_---0RF_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16897_02 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA0RG_0RC0LE_0RF0LE_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_16897_03 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA1LE_---0LC_0LG0LC_0RG0RA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA1RE_---0RC_0RG0RC_0LG0LA_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16897_04 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA1RF_---1LE_1RF0LC_1LE1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16897_05 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA1RG_0LE1LD_1LA0LC_1RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA1LG_0RE1RD_1RA0RC_1LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16897_06 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16897_07 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_0LG0RE_---0LF_0RC1LD_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16897_08 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_0LG1RE_---1LB_0RC1LD_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16897_09 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_1RC0LE_1LD1LC_0RC0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16897_10 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RD_1LA0LE_0LD0LF_0RB1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16897_11 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LC_1RE0LC_1LC0RA_0RG1RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16897_12 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LC_1RE0LC_1LG0RA_0RE1RC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16897_13 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LC_1RE0LC_1RA0RA_0RE0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16897_14 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LC_1RE0LC_1RA0RA_0RG1RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
