(* SBC7_14666.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14666) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14666_00 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF1LD_0RE1RA_0RG0LB_---0RA_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14666_01 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF1LD_0RE1RA_0RG0LB_---0RA_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14666_02 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RG1LD_0RE1RA_0RF0LE_0LB0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14666_03 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RG1LD_0RE1RA_0RG0LF_1LC---_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14666_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_---0LD_0LE1RA_1RA1LF_1LG0RD_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_---0RD_0RE1LA_1LA1RF_1RG0LD_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A G [0] [1] [1;1;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_14666_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LA1LD_1LE---_0RF0LB_1RG1LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_0RA1RD_1RE---_0LF0RB_1LG1RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14666_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD1LD_1RA0RE_1LA0LB_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14666_07 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD1LD_1RA1RE_1RE0LF_0RC0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14666_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD1LD_1RA1RE_1RE0LF_1RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14666_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LF0LD_0RE0LA_1LA0RG_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14666_10 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LF1LD_0LE---_1RA1LE_0RA1RG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14666_11 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LF1LD_0LE---_1RA1LE_0RA1RG_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14666_12 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LF1LD_0LE---_1RA1LE_0RA1RG_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14666_13 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RA0LD_0LE0LE_1RC0LC_1RG---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14666_14 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RA0LD_0LE0LG_1RC0LC_1RG---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
