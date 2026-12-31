(* SBC7_16813.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16813) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16813_00 : ~halts (TM_from_str "1RB1RD_0LC1RD_---1LA_1RE0LE_1RF1LF_1LC0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LD_---1RA_1LE0RE_1LF1RF_1RC0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F A C [1] [1] [1;0;1;0] [1] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16813_01 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16813_02 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16813_03 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16813_04 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16813_05 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16813_06 : ~halts (TM_from_str "1RB1RD_0LC1RD_1LA0RD_1RE1LF_1RC0RG_0RE0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16813_07 : ~halts (TM_from_str "1RB1RD_0LC1RD_1LB0LD_1RE0LA_0RF0RG_0RB0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_16813_08 : ~halts (TM_from_str "1RB1RD_0LC1RE_1LA0LD_1RE0LE_1RF0RG_1RA0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16813_09 : ~halts (TM_from_str "1RB1RD_0LC1RE_1LF1LD_0LE1RF_1LA0LB_1LG0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LE_1RF1RD_0RE1LF_1RA0RB_1RG0LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16813_10 : ~halts (TM_from_str "1RB1RD_0LC1RF_0LF1LD_0LE1LG_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16813_11 : ~halts (TM_from_str "1RB1RD_0LC1RF_1RG0LD_1LE0RC_1LA1LD_---1RG_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16813_12 : ~halts (TM_from_str "1RB1RD_0LC1RG_0LD1LB_1RE1RA_0RF---_0RA0RE_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16813_13 : ~halts (TM_from_str "1RB1RD_0LC1RG_0LD1LB_1RE1RA_0RF---_0RA0RE_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16813_14 : ~halts (TM_from_str "1RB1RD_0LC1RG_0LD1LB_1RE1RA_0RF---_0RA0RE_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.
