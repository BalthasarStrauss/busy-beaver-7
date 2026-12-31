(* SBC7_19552.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19552) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19552_00 : ~halts (TM_from_str "1RB1LD_0LC1RD_1LA1LA_1RE0LA_1RC1RF_0RG0RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19552_01 : ~halts (TM_from_str "1RB1LD_0LC1RD_1LE0LD_1RC0RG_1RF0LE_0RB1LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19552_02 : ~halts (TM_from_str "1RB1LD_0LC1RD_1RB1LA_1RE0LA_1RC1RF_0RG0RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19552_03 : ~halts (TM_from_str "1RB1LD_0LC1RD_1RF1LA_1RE0LA_1RC1RG_0LC---_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19552_04 : ~halts (TM_from_str "1RB1LD_0LC1RD_1RF1LA_1RE0LA_1RC1RG_1LG---_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19552_05 : ~halts (TM_from_str "1RB1LD_0LC1RE_0LE1LD_0RE0LC_1LG0RF_1RA---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LE_0RE1RD_0LE0RC_1RG0LF_1LA---_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_19552_06 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LA1LD_0LB0LG_0RF---_1RG1RA_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B G [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19552_07 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RE1LD_0LE0RF_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LE_1LE1RD_0RE0LF_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19552_08 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LG1RD_1LE0LE_0RC0RB_0RC1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19552_09 : ~halts (TM_from_str "1RB1LD_0LC1RF_1RB1RD_1LE0LA_---1LC_0RG1RB_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19552_10 : ~halts (TM_from_str "1RB1LD_0LC1RF_1RD1LD_0LE0RA_1LC1LG_0RD1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19552_11 : ~halts (TM_from_str "1RB1LD_0LC1RG_0RE1LD_0LB1LC_1LF0RA_1RE0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19552_12 : ~halts (TM_from_str "1RB1LD_0LC1RG_0RE1LD_0LB1LC_1LF0RA_1RE1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19552_13 : ~halts (TM_from_str "1RB1LD_0LC1RG_0RE1LD_0LB1LG_1LF0RA_1RE0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19552_14 : ~halts (TM_from_str "1RB1LD_0LC1RG_0RE1LD_0LB1LG_1LF0RA_1RE1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
