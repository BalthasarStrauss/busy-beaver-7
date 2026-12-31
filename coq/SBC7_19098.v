(* SBC7_19098.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19098) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19098_00 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_0RE0LA_0LA1RC_1RG0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19098_01 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_0RE0LA_0LA1RC_1RG0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19098_02 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LE_0LC1RF_1LC1RE_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19098_03 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LE_0RB1RF_1LC1RE_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19098_04 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LE_1LE1RF_1LC1RE_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19098_05 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LE_1RE1RF_1LC1RE_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19098_06 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0LG_0LE1RA_1RF---_1LG0LE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0RG_0RE1LA_1LF---_1RG0RE_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_19098_07 : ~halts (TM_from_str "1RB0RF_1LB1LC_0RD0LA_1RG1LE_1LF0RA_0LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0LD0RA_1LG1RE_1RF0LA_0RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19098_08 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19098_09 : ~halts (TM_from_str "1RB0RF_1LB1RC_---0LD_0LE1LD_1RE1RA_1RD0RG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19098_10 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RF1LD_0LF0LE_0LC1LG_0RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19098_11 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RF1LD_0LF0LE_0LC1RC_0RA0LG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_19098_12 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LB_1RE0LG_0RA0LF_0RD0LF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RB_1LE0RG_0LA0RF_0LD0RF_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19098_13 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LC_0LE0LB_0RF0RD_1RG1LD_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RC_0RE0RB_0LF0LD_1LG1RD_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19098_14 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LC_0LE0LB_0RF0RF_1RG1LD_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RC_0RE0RB_0LF0LF_1LG1RD_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
