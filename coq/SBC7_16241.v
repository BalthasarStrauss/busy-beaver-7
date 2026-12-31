(* SBC7_16241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16241_00 : ~halts (TM_from_str "1RB1LE_0RC1RD_1RD1RB_0LA1LG_1LF0RC_0RF1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1LD1LB_0RA1RG_1RF0LC_0LF1RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16241_01 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD0RB_1LA---_0RF0LE_0RG0LG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16241_02 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD0RG_1RE0LE_0RF0LE_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16241_03 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD0RG_1RE0LE_0RF0LE_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16241_04 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD0RG_1RE1LC_0RF---_1LC0LG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16241_05 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD0RG_1RE1LC_0RF---_1LC1RB_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16241_06 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD1RF_0LE---_0LA0RF_0RG0RD_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16241_07 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0RB_1LE1RA_0LF1RB_0LA0LG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_16241_08 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0RG_1LE1RA_0LF1RB_0LA0LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16241_09 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0RG_1LE1RA_0LF1RB_0LA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_16241_10 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0RG_1LE1RA_0LF1RB_0LA0RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_16241_11 : ~halts (TM_from_str "1RB1LE_0RC1RE_0RD0RG_1LE1RA_0LF1RB_1RE0LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010111 d1=010011 d1a=01 *)
Lemma sbc7_16241_12 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0LB_1LE0RD_1RF0LC_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A B [0] [1] [0;1;1] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16241_13 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA0LF_1LD1LG_0RA---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA0RF_1RD1RG_0LA---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16241_14 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA0RG_0LF---_1LC0LD_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA0LG_0RF---_1RC0RD_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
