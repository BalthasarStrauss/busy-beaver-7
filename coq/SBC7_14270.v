(* SBC7_14270.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14270) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14270_00 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LA1LD_1LE0RE_1RC0RA_1LB---_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14270_01 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LD0LB_0RE---_0LA0RF_0LB1RA_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1RD0RB_0LE---_0RA0LF_0RB1LA_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14270_02 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LE0RD_---1LB_0LF0LB_1RE0RF_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1RE0LD_---1RB_0RF0RB_1LE0LF_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14270_03 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LE0RD_0RB0LD_0RA1RD_1RD---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_14270_04 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LE1RD_---1RE_0LF0RE_0RA0LB_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14270_05 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RA0LD_1LE1LA_1LC1LC_---0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1LA0RD_1RE1RA_1RC1RC_---0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14270_06 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RA0RD_1RC1RE_0LA0LC_1LA1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14270_07 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD0LB_0LC1RE_1RF1RA_0RC0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14270_08 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD0LB_0LE1RE_1RF1RA_0RC0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14270_09 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD0LB_0RA1RE_1RF1RA_0RC0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14270_10 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD0LB_1RB1RE_1RF1RA_0RC0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14270_11 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0RD_1RG0RB_---0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14270_12 : ~halts (TM_from_str "1RB0LF_1RC---_0LD0RE_1RF1LC_0RF0LB_0RG0LC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14270_13 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1RG_0LE1LD_1RF1RG_1RC0RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14270_14 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LE_1LE1RG_0LA0RG_1LE1LE_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.
