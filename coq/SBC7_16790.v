(* SBC7_16790.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16790) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16790_00 : ~halts (TM_from_str "1RB1RC_1LC1RG_---1LD_1LE1LA_1LF0RF_0RA0LD_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_---1RD_1RE1RA_1RF0LF_0LA0RD_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16790_01 : ~halts (TM_from_str "1RB1RC_1LC1RG_---1LD_1LE1LA_1LF0RF_0RA0LD_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_---1RD_1RE1RA_1RF0LF_0LA0RD_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16790_02 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LC_1LE1LF_0RA---_0LG0LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0RD0RC_1RE1RF_0LA---_0RG0RB_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_16790_03 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16790_04 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LE0RD_0RB1LC_1RF0LA_0RB---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16790_05 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LF0RD_0RB1RE_0LF---_1RD0LD_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_16790_06 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RA1RD_1LD0LE_1RA0LF_1LA0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A C [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16790_07 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RF1LD_0LE0RD_1LB0LE_0RA0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_1LF1RD_0RE0LD_1RB0RE_0LA0LF_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16790_08 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RF1LD_0RA0LE_0LC1LA_1RD1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16790_09 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1LF_1LA1LE_1LG1RF_0RE0RC_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_0RD1RF_1RA1RE_1RG1LF_0LE0LC_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16790_10 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_1RA0LC_1LD1RF_0RD0RG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16790_11 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_1RA0LC_1LD1RF_0RD0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16790_12 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_1RA0LC_1LD1RF_0RD0RG_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16790_13 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RD_1RE0LE_1LF0RG_0LA1LC_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_16790_14 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RD_1RE0LE_1LF0RG_0LA1LC_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.
