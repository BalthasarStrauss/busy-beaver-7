(* SBC7_8347.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8347) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=01 qR=11 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_8347_00 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD1LC_0RE1LA_1LB0RD_1LF0LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD1RC_0LE1RA_1RB0LD_1RF0RG_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0;1] [1;1] [1;0;1] [1;1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8347_01 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD0LA_1RE---_1LF0RF_0RG1LB_1LB0RD") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat B E G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8347_02 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RF_0RA0RD_0RG0LF_1RE---") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8347_03 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE1RF_0RF0RD_0RG0LE_0LB---") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=01 qR=00 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_8347_04 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE---_1LF1LE_0RC1RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0;1] [0;0] [0;1] [0;0] [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=01 qR=00 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_8347_05 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_0LE0RA_1LF1LE_0RD1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0;1] [0;0] [0;1] [0;0] [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8347_06 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1LG_1RE1RC_0RF1RF_1RA0RE_1LF1LD") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8347_07 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RB_1RD1RE_1RF1RG_0RA0RE_0LA0LF") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 20000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=11 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8347_08 : ~halts (TM_from_str "1RB0LC_1LA1LD_1RA1LE_0LC0RD_0LF1LD_1RB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1LA1RE_0RC0LD_0RF1RD_1LB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1;1] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8347_09 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB0LC_0RD1LF_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1RD_1LB0RC_0LD1RF_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 5%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7 mir=True T0=25000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_8347_10 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0LD_1LB0LF_0RF---_0LG0LB_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0RD_1RB0RF_0LF---_0RG0RB_0LA1LA")). check_mirror_id7_bec. solve_sbc7_vm 25000%N 2%nat G B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8347_11 : ~halts (TM_from_str "1RB0LC_1LC1LD_0RG0RB_0LE0RD_1RA1LF_0LA0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_0LG0LB_0RE0LD_1LA1RF_0RA0LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7 mir=True T0=25000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_8347_12 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LG_1LE0RE_0LB1RF_0LD0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RG_1RE0LE_0RB1LF_0RD0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 25000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=11 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_8347_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RA1RD_1LA0LB_1RF1LC_0LF1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0;0] [1;1] [0;1] [1;1] [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8347_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RA1LC_---0LE_1RF0RG_0RB0LF_1LA1RD") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat C E D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 20000%N. Qed.
