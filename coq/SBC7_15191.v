(* SBC7_15191.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15191) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15191_00 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RF0LD_1RE0LD_0RF1LC_0LB1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_15191_01 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RG1LD_1RE0LB_1RA1RF_1RG0RE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15191_02 : ~halts (TM_from_str "1RB0RG_1LC1LC_0RF1LD_0LE0RA_1RC0LC_1LD1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15191_03 : ~halts (TM_from_str "1RB0RG_1LC1LC_1RE0RD_0LG0RE_0LF1RA_0RC1LD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_15191_04 : ~halts (TM_from_str "1RB0RG_1LC1LC_1RF1LD_1RE1LF_0LC1LE_0RA---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RC_1LF1RD_1LE1RF_0RC1RE_0LA---_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15191_05 : ~halts (TM_from_str "1RB0RG_1LC1LD_---1LD_1RE0LE_0LA0RF_0RB1RA_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_---1RD_1LE0RE_0RA0LF_0LB1LA_1RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15191_06 : ~halts (TM_from_str "1RB0RG_1LC1LD_---1LD_1RE0LE_0LA0RF_0RB1RA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_---1RD_1LE0RE_0RA0LF_0LB1LA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15191_07 : ~halts (TM_from_str "1RB0RG_1LC1LD_---1LD_1RE0LE_0LA0RF_0RC1RA_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_---1RD_1LE0RE_0RA0LF_0LC1LA_1RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15191_08 : ~halts (TM_from_str "1RB0RG_1LC1LD_---1LD_1RE0LE_0LA0RF_0RC1RA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_---1RD_1LE0RE_0RA0LF_0LC1LA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15191_09 : ~halts (TM_from_str "1RB0RG_1LC1LD_---1LD_1RE0LE_0LA0RF_1RE1RA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_---1RD_1LE0RE_0RA0LF_1LE1LA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15191_10 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LD1LC_1RD1RE_0RF0RA_---0LB_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15191_11 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LD1LC_1RD1RE_0RF0RA_---0LB_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15191_12 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LD1LC_1RD1RE_1RF0RA_---0LA_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15191_13 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LD1LC_1RD1RE_1RF0RA_---0LC_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15191_14 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LD1LC_1RD1RE_1RF0RA_---0LC_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
