(* SBC7_13771.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13771) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13771_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LC1LA_0LE0RA_1RC0RG_1RE---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_0RC1RA_0RE0LA_1LC0LG_1LE---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13771_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LC1LA_0LE0RA_1RC0RG_1RE---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_0RC1RA_0RE0LA_1LC0LG_1LE---_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13771_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LC1LA_0LE0RA_1RC0RG_1RE---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_0RC1RA_0RE0LA_1LC0LG_1LE---_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13771_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD0RA_1LE1RD_1RC0LD_0RG1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_13771_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD1LE_1LE1LD_0LF0LG_1RA1RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_0RD1RE_1RE1RD_0RF0RG_1LA1LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B D [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13771_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD1RG_1RE1LA_1LB1RG_---1LE_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13771_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0LB_1LE1RA_1LF0RA_0RC0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13771_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0LB_1LE1RA_1LF0RA_0RC1RG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13771_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0RA_1LE0RG_1LB0LE_0RC0LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13771_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0RA_1LE0RG_1LB0LE_0RC0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13771_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0RA_1LE1RG_1LB0LE_0RC0LF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13771_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0RA_1LE1RG_1LB0LE_0RC0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13771_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0RG_1LE0LF_1RF0RE_1RA1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_0LD0LG_1RE0RF_1LF0LE_1LA1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13771_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD1LB_1LE1RB_0LB0RA_0LD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13771_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD1LC_1LE1RB_0LB0RA_0LD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
