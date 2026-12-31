(* SBC7_19399.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19399) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19399_00 : ~halts (TM_from_str "1RB1LC_0LA1RF_0RD0LF_1LE1LD_0RB---_1LG0RC_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_0LD0RF_1RE1RD_0LB---_1RG0LC_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B F [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19399_01 : ~halts (TM_from_str "1RB1LC_0LA1RF_0RD0LF_1LE1LD_0RB---_1LG0RC_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_0LD0RF_1RE1RD_0LB---_1RG0LC_1LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B F [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19399_02 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1LE_---0LE_1RG1LA_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19399_03 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1RE_---0LE_0RF1LA_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19399_04 : ~halts (TM_from_str "1RB1LC_0LA1RG_0LD0RE_1RE1RB_0RF0LF_1LB1RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19399_05 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0LG_1LC0RA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19399_06 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD1LD_1LF0LE_1RF0LE_0RB0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_1LD1RD_1RF0RE_1LF0RE_0LB0RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19399_07 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD1LF_1RE0LD_0RB0LE_1LE0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_1LD1RF_1LE0RD_0LB0RE_1RE0RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19399_08 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD1RE_1RF0RE_0RD0LE_1LF0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19399_09 : ~halts (TM_from_str "1RB1LC_0LB0RC_1RD---_1LE0RG_1LF0LE_0RA0LG_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0LC_1LD---_1RE0LG_1RF0RE_0LA0RG_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19399_10 : ~halts (TM_from_str "1RB1LC_0LB1LC_1LD1RF_0LE0RG_1RA1RB_0RD0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19399_11 : ~halts (TM_from_str "1RB1LC_0LC---_0LC1LD_1LE0RA_1RF0RC_1RB1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19399_12 : ~halts (TM_from_str "1RB1LC_0LC---_0LD1RD_0RE0LA_1LF0RD_1RF0RG_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19399_13 : ~halts (TM_from_str "1RB1LC_0LC---_0LD1RD_0RE0LG_1RF0RD_1LD1RA_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19399_14 : ~halts (TM_from_str "1RB1LC_0LC---_0LD1RD_1RE0LA_0RF1LG_1LC1RA_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
