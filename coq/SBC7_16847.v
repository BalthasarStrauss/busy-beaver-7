(* SBC7_16847.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16847) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16847_00 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE1RG_1RA0LF_1LC0RF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16847_01 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_1LE---_1LA0RF_0LG0LF_0LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16847_02 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_1LE0LF_1LA0RD_0LG---_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16847_03 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_1LE0LF_1LA0RD_0LG---_0LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16847_04 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_1LE0RG_1LA0RF_0LC0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16847_05 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_1LE0RG_1LA1LF_1RD0RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_16847_06 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RG_1LA1LE_1RA0RF_0LA0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16847_07 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE---_1RF1LF_1RC0RG_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16847_08 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE0LG_1RF1LF_1RC0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16847_09 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE1RG_1RA0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16847_10 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16847_11 : ~halts (TM_from_str "1RB1RD_0RC1RB_1RD---_1LE1RE_0LA0RF_1LG0LF_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1LD---_1RE1LE_0RA0LF_1RG0RF_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16847_12 : ~halts (TM_from_str "1RB1RD_0RC1RC_0LD---_1LE0RG_0LF0LC_1RF0RD_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16847_13 : ~halts (TM_from_str "1RB1RD_0RC1RC_0RD0RB_0RE0LE_1LF1RG_1LC1LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16847_14 : ~halts (TM_from_str "1RB1RD_0RC1RC_0RD0RB_0RE0LG_0LF---_0LG1LA_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
