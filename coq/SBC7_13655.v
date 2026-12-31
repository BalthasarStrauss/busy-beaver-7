(* SBC7_13655.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13655) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13655_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_0RE1LF_1LD1LF_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13655_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_0RE1LF_1LF---_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13655_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_0RE1LF_1LF0RG_0LA1RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13655_03 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_0RE1LF_1LF1RG_0LA1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13655_04 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_0RE1LG_1LF0RA_0LA---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13655_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_0RE1LG_1LF0RA_0LA---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13655_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_1RE0LF_1LE0LA_0RC0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13655_07 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_1RE0LF_1LE0LA_0RC1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13655_08 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_1RE1LF_1LE0LA_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13655_09 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_1RE1LG_1LE0LA_0RC---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13655_10 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RA_1RE1LG_1LE0LA_0RC---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13655_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RG_1LE0RA_1LA1LE_---1RC_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1LG_1RE0LA_1RA1RE_---1LC_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010111 d1=010011 d1a=01 *)
Lemma sbc7_13655_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_0RD1RA_1LE0LC_1LA0RE_---1RG_1RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G C [0] [1] [0;1;1] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_13655_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_0RD1RG_1LC0LE_1LA---_1LB1LC_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13655_14 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_0LE1RC_1LA0LG_0RA---_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_0RE1LC_1RA0RG_0LA---_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
