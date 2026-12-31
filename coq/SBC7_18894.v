(* SBC7_18894.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18894) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_18894_00 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE1LD_0LB0RD_1RF---_0RA0LA_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_18894_01 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RF1LD_1RE0LF_1LC1RB_0LE1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_18894_02 : ~halts (TM_from_str "1RB0RC_0LC0RD_0LF1RD_0RE1LF_1LF1RA_0LG---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18894_03 : ~halts (TM_from_str "1RB0RC_0LC0RD_1RD0LD_1RE---_1LF0RF_0RB0LG_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18894_04 : ~halts (TM_from_str "1RB0RC_0LC0RD_1RF0RD_1LE---_0LB0LA_1RF0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18894_05 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LA0RD_1LE---_0LF1RA_0RG1LB_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18894_06 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LA0RD_1LE---_0LF1RA_0RG1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18894_07 : ~halts (TM_from_str "1RB0RC_0LC0RE_0RE0LD_1LE0LG_1LF0RF_1LA1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_0LE0RD_1RE0RG_1RF0LF_1RA1LC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18894_08 : ~halts (TM_from_str "1RB0RC_0LC0RE_0RG1RD_1LE---_1RA0LF_0LC0LB_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18894_09 : ~halts (TM_from_str "1RB0RC_0LC0RE_0RG1RD_1LE---_1RA0LF_0LC0LF_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18894_10 : ~halts (TM_from_str "1RB0RC_0LC0RF_0LA0RD_0LE---_1RF0LF_0RG0LC_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18894_11 : ~halts (TM_from_str "1RB0RC_0LC0RF_0RF0LD_1LE0RC_1LA0LA_1RD1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18894_12 : ~halts (TM_from_str "1RB0RC_0LC0RF_0RF0LD_1LE0RC_1LA0LA_1RD1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18894_13 : ~halts (TM_from_str "1RB0RC_0LC0RF_1LE0RD_0RB1LB_1LA1RC_0LG1RA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18894_14 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RB1RD_1LE---_0RC0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
