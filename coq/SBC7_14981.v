(* SBC7_14981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_14981_00 : ~halts (TM_from_str "1RB0RF_0LC1RC_0LE1LD_1LC0RA_1LA0LA_1RG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LC_0RE1RD_1RC0LA_1RA0RA_1LG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_14981_01 : ~halts (TM_from_str "1RB0RF_0LC1RC_1LG0RD_0RE0RA_1LF1RC_0RE---_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14981_02 : ~halts (TM_from_str "1RB0RF_0LC1RD_0LE0LD_1LC1LF_1LA---_0LG0RF_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LD_0RE0RD_1RC1RF_1RA---_0RG0LF_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14981_03 : ~halts (TM_from_str "1RB0RF_0LC1RD_0LE0RD_0RE---_1LF1RA_0LG0RB_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14981_04 : ~halts (TM_from_str "1RB0RF_0LC1RD_0LE0RD_1LB0RA_1RF0LC_1RA0RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14981_05 : ~halts (TM_from_str "1RB0RF_0LC1RD_0LE0RD_1LB0RA_1RF0LC_1RA1RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14981_06 : ~halts (TM_from_str "1RB0RF_0LC1RD_0RF1LD_0LE0RE_1LB1RG_0LG1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14981_07 : ~halts (TM_from_str "1RB0RF_0LC1RD_0RF1LD_0LE0RE_1LB1RG_1RB1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14981_08 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LD1RC_0RA0LE_1LB0LC_1RG---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14981_09 : ~halts (TM_from_str "1RB0RF_0LC1RD_1RD0LC_1LE1RG_1LC1RF_---0RD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14981_10 : ~halts (TM_from_str "1RB0RF_0LC1RD_1RE1LD_1LE1RG_1RA0LB_---1RB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14981_11 : ~halts (TM_from_str "1RB0RF_0LC1RD_1RF0RD_0LE0LC_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14981_12 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF0RG_0RA0LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14981_13 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1LA_0RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14981_14 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1RA_0RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
