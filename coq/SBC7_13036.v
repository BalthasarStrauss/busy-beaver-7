(* SBC7_13036.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13036) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13036_00 : ~halts (TM_from_str "1RB---_1LC1RE_0LE1RD_0RE0LC_1RF0LG_0RB0RA_1LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_13036_01 : ~halts (TM_from_str "1RB---_1LC1RE_0LE1RD_1LE1RC_0LG0LF_1LE0RB_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RE1LD_1RE1LC_0RG0RF_1RE0LB_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13036_02 : ~halts (TM_from_str "1RB---_1LC1RE_0RF0LD_1RE1LF_0RB0LG_0LE0LA_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LF0RD_1LE1RF_0LB0RG_0RE0RA_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_13036_03 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LB_1RB0RD_0RF0RA_1RG0LB_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13036_04 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_1RA0LE_0LG0RF_0LD0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RB_1LA0RE_0RG0LF_0RD0LE_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13036_05 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_0LB1RF_0RD1LC_0RG---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13036_06 : ~halts (TM_from_str "1RB---_1LC1RE_1RE0LD_0RE1RF_1LF0RA_0RG0RD_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13036_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RB0LC_1RD0LD_0RG1RA_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13036_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RD1LC_1RA0LD_1RG1RC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_13036_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1RC0RA_1LF1LC_0RG0RC_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_13036_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1RC0RA_1LF1LC_0RG0RC_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13036_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD0LG_0RC1RA_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13036_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD1RG_0RC1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13036_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD1RG_0RC1LE_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13036_14 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_0RB0LC_1RD1LF_0LD1LG_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE1LD_0LB0RC_1LD1RF_0RD1RG_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
