(* SBC7_12637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12637_00 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RE_0LE0LE_0RG1LA_0LC---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12637_01 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1RF_---0LE_1RB1LA_0RG0LE_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12637_02 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_1LE---_1LA0RF_0LG0LF_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12637_03 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD---_0LE1RA_1RF0LF_0LD0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12637_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_0LF1LE_1RF1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_12637_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC1RG_1LF0RG_1RF1LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [1] [0] [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12637_06 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_0LF1RG_0RB---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12637_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LF1RG_1LA---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12637_08 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12637_09 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB0RF_1LE0LG_1LB0LD_0RA1LC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12637_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_0RD0RA_1LA1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_12637_11 : ~halts (TM_from_str "1RB1RE_0LC0LF_1LE0LD_1LB---_0RA0RG_0RC0RF_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B C E [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12637_12 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RE1LD_1LB0RA_0RA1RB_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1LE1RD_1RB0LA_0LA1LB_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12637_13 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LF1LD_1LE0RA_1RD0LC_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_12637_14 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA0LF_0RC0LD_0RE0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA0RF_0LC0RD_0LE0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
