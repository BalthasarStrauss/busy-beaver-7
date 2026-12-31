(* SBC7_14806.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14806) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14806_00 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RE1RA_1RF0RD_1RG1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_14806_01 : ~halts (TM_from_str "1RB0RE_0LC0LC_0RG1LD_0LE0LB_1LF0RF_1RG---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14806_02 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RE1LD_0LE0LB_1RF1RA_0RG---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_14806_03 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RE1LD_0LE0LB_1RF1RA_1RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E D [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_14806_04 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RE1LD_0LE0LB_1RF1RA_1RG---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_14806_05 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RF1LD_0LE0LB_1LC0RC_1RA1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;0;1] [0] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=110111 d1a=1 *)
Lemma sbc7_14806_06 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RF1LD_0LE0LB_1LC1RC_1RA1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [0;1;0] [1] [1;1;0;1;0;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14806_07 : ~halts (TM_from_str "1RB0RE_0LC0LD_1RA1LD_1LE1LF_1RA1LC_0LG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RD_1LA1RD_1RE1RF_1LA1RC_0RG0RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_14806_08 : ~halts (TM_from_str "1RB0RE_0LC0LE_1LD1LB_0RA0RF_1RD1LC_0LG0LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_1RD1RB_0LA0LF_1LD1RC_0RG0RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14806_09 : ~halts (TM_from_str "1RB0RE_0LC0LE_1RE1RD_0LB---_0RF1LG_1LB1RC_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14806_10 : ~halts (TM_from_str "1RB0RE_0LC0LE_1RF0LD_1RE1RG_1LF0LA_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14806_11 : ~halts (TM_from_str "1RB0RE_0LC0LE_1RG1LD_0LE1LB_1LF0RG_0RD1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14806_12 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LG1LD_1RA0RF_1RD---_0RA1LC_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14806_13 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LG1LD_1RA0RF_1RD---_0RA1LC_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14806_14 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LG1LD_1RA0RF_1RD---_0RA1LC_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
