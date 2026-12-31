(* SBC7_20167.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20167) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20167_00 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LD1RB_0RA1LE_0LF0LG_1RD0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RD1LB_0LA1RE_0RF0RG_1LD0RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20167_01 : ~halts (TM_from_str "1RB1RD_1LC0RB_0RE0LD_1LA1LC_1RB1RF_1RC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20167_02 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0LD_0RE0LG_1RF1LB_0RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0RD_0LE0RG_1LF1RB_0LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20167_03 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LA0LC_1RE1LG_1LA0RF_1RA1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20167_04 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RF0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20167_05 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RA0LD_0RE0LF_0LC0RG_1LC1RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20167_06 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RA0LD_0RE0LF_0LC1RG_1LC1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20167_07 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RA0LD_0RE0LF_0LC1RG_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20167_08 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RB1RA_0RE0LF_1LB0RA_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20167_09 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RB1RA_0RE0LF_1LB0RA_0RC1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20167_10 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RB1RA_0RE0LF_1LB0RC_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20167_11 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RB1RA_0RE0LF_1LB0RC_0RC1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20167_12 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RB1RA_0RE0LF_1LB1RE_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20167_13 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RB1RA_0RE0LF_1LB1RE_0RC1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20167_14 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LG0RA_0LB---_0RF0RD_1LC1RG_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
