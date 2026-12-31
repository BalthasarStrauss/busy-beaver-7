(* SBC7_15232.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15232) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=11000 d1=11001 d1a=- *)
Lemma sbc7_15232_00 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD0RF_1LB1RE_1LF0LC_0RA0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F G [1] [0] [0;1;0] [0] [1;1;0;0;0] [1;1;0;0;1] [0;1;0;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_15232_01 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LC0LD_1LE0RA_1LF---_0LG1LE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1RC0RD_1RE0LA_1RF---_0RG1RE_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15232_02 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD---_1LE0RE_1LA0RF_1LA0LG_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD---_1RE0LE_1RA0LF_1RA0RG_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15232_03 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0RA_0LE1LE_1RB1RF_1RD0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_15232_04 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RE_0LG0LE_0RF1LF_0LA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15232_05 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD0LD_0RE1LD_1LF1RA_0LC---_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_15232_06 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD0RA_0LE---_1LF1LE_0LG0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1LD0LA_0RE---_1RF1RE_0RG0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15232_07 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RA_1LB0LD_0RF0LB_0RD0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_15232_08 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RD_0LA0LE_1RA1LF_0LB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0LD_0RA0RE_1LA1RF_0RB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15232_09 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD0LF_0LE---_1RA0LF_1LB1LA_0RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_15232_10 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD0LF_1LE1LB_0RA0LF_0RG0LD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [0] [0] [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15232_11 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD1RF_0LE0RA_0RD1LC_1LF0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15232_12 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD1RF_0LE0RA_0RD1LC_1LF0LC_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15232_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LC1LD_1RF0LE_0LB0RD_1LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_0RC1RD_1LF0RE_0RB0LD_1RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15232_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LC1LD_1RF0LE_0LB0RD_1LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_0RC1RD_1LF0RE_0RB0LD_1RG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
