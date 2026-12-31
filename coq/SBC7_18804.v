(* SBC7_18804.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18804) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18804_00 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1RD_1LE0LG_1RB0LF_0RB0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RD1LD_1RE0RG_1LB0RF_0LB0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18804_01 : ~halts (TM_from_str "1RB0RA_0LC0RD_0LE0RD_1LB0RG_1LF---_1RD0LG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18804_02 : ~halts (TM_from_str "1RB0RA_0LC0RD_1LG1RD_1LE0RF_1RA0LD_0LB---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18804_03 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1RC_0RC0LE_1RA1LF_0RF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18804_04 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1RC_1RA0LE_1RA1LF_0RF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18804_05 : ~halts (TM_from_str "1RB0RA_0LC0RF_---1RD_1LC1LE_0RC0LF_1RA1LG_1RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18804_06 : ~halts (TM_from_str "1RB0RA_0LC0RF_---1RD_1LE---_0RC0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18804_07 : ~halts (TM_from_str "1RB0RA_0LC0RF_---1RD_1LE---_1RA0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18804_08 : ~halts (TM_from_str "1RB0RA_0LC0RF_---1RD_1LE0LB_1RA0LD_1RG0LD_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18804_09 : ~halts (TM_from_str "1RB0RA_0LC0RF_---1RD_1LE0LD_0RC0LF_1RA1LG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18804_10 : ~halts (TM_from_str "1RB0RA_0LC0RF_0LF1LD_1RE1RA_0LD1LB_1RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18804_11 : ~halts (TM_from_str "1RB0RA_0LC0RF_0RA1RD_1LE---_0LD0LF_1RA0LG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18804_12 : ~halts (TM_from_str "1RB0RA_0LC0RF_0RF1RD_1LE---_0LC0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18804_13 : ~halts (TM_from_str "1RB0RA_0LC0RF_0RG1RD_1LE1LG_0RC0LF_1RA1LC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_18804_14 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LE1RD_0RB1RE_0LA0LB_0RG---_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [0;1;0] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.
