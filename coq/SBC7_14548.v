(* SBC7_14548.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14548) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_14548_00 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RA1LD_0LE1LG_1LB---_0RD0RE_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_14548_01 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RA1LD_0LE1LG_1LB---_0RD0RE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14548_02 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RD0LC_1LE0RG_1RA0LF_0RD0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14548_03 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RD1LB_1RE---_1LF1LA_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14548_04 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RE1LD_1LB0RB_0RD0LG_0LA0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1LE1RD_1RB0LB_0LD0RG_0RA0RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14548_05 : ~halts (TM_from_str "1RB0RB_0LC1RG_0LF1RD_0RE1LD_1LC1RA_1LD1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14548_06 : ~halts (TM_from_str "1RB0RB_0LC1RG_0LF1RD_0RE1LD_1LC1RA_1RA1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14548_07 : ~halts (TM_from_str "1RB0RB_0LC1RG_0LF1RD_0RE1LD_1LC1RA_1RG1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14548_08 : ~halts (TM_from_str "1RB0RB_0LC1RG_0RE0LD_1LE---_1RF0LB_1LC1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LG_0LE0RD_1RE---_1LF0RB_1RC1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14548_09 : ~halts (TM_from_str "1RB0RB_0LC1RG_0RF1LD_1LE0LA_0LF0RC_1RA---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14548_10 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LD1RC_1RE0LC_0LC0RF_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14548_11 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LD1RC_1RE0LC_0RB0RF_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14548_12 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LD1RC_1RE0LC_1LC0RF_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14548_13 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LD1RC_1RE0LC_1LC1RF_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14548_14 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LD1RC_1RE0LC_1LD0RF_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
