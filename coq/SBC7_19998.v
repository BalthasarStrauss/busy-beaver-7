(* SBC7_19998.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19998) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19998_00 : ~halts (TM_from_str "1RB1RA_0LC0RG_0LC1RD_1LE0RA_---0LF_1LG0LC_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19998_01 : ~halts (TM_from_str "1RB1RA_0LC0RG_1LD1RC_1LF0LE_0LB0RB_1RA---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19998_02 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19998_03 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RE1LD_1LB0LA_0RF1RB_---0RA_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19998_04 : ~halts (TM_from_str "1RB1RA_0LC1LC_0LF0RD_1RE0LC_0LF0RA_1LD1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RC_0RF0LD_1LE0RC_0RF0LA_1RD1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F B [1] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_19998_05 : ~halts (TM_from_str "1RB1RA_0LC1LG_0LD1LB_1RE0LA_1LF1RF_---1LD_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RG_0RD1RB_1LE0RA_1RF1LF_---1RD_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_19998_06 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LF1RD_1RE0LG_0RC0RF_0LD---_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19998_07 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RE1LD_0LC1LF_1LA1LA_0RG0RC_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19998_08 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RE1LD_0LC1LF_1LA1LA_1RG0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19998_09 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RE1LD_0LC1LF_1LE1RA_1RG0RC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19998_10 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RE1LD_0LC1LF_1RA1LA_0RG0RC_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19998_11 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RE1LD_0LC1LF_1RA1LA_1RG0RC_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19998_12 : ~halts (TM_from_str "1RB1RA_0LC1RG_---1RD_0LE1LG_1RF1LD_1RA1RA_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19998_13 : ~halts (TM_from_str "1RB1RA_0LC1RG_0RE1LD_0LC1LG_1LF0LC_1RA---_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19998_14 : ~halts (TM_from_str "1RB1RA_0LC1RG_1LE0RD_1RE---_0RB1LF_0LG0LD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1LG_1RE0LD_1LE---_0LB1RF_0RG0RD_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
