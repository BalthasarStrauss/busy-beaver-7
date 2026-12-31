(* SBC7_13493.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13493) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13493_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LG_1RE0LA_0RF---_1RB0RG_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13493_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LG_1RE0LA_0RF---_1RB0RG_0RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13493_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD1LA_1RE0LF_1LC0LB_0RG0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_0RD1RA_1LE0RF_1RC0RB_0LG0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13493_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LD_0LF1LE_---0LB_1RA0LG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB1RD_0RF1RE_---0RB_1LA0RG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13493_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0LE1RA_1RF0RE_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13493_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RE_1RF0RD_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D D [1] [1] [0;0;1] [1] [0;0;1;1;0] [1;0;1;1;0] [0;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01010 d1=11010 d1a=1 *)
Lemma sbc7_13493_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RF_0RB0RD_1RA0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [1] [1] [0;1;0] [1] [0;1;0;1;0] [1;1;0;1;0] [0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13493_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_0RE0RD_1RF0LE_0RA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13493_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RG_1RE1RF_0RF0RD_1RG0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13493_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RA1RE_1RG1RF_---0RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13493_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LB1RE_0RA0RF_0LE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13493_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LB1RE_0RA0RF_1RB0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13493_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LB1RE_0RA0RF_1RD0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13493_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LC0RE_1RF0RG_0RA1LB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13493_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LC0RE_1RF1RG_0RA1LB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
